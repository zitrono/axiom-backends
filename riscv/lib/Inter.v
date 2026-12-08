(* Alpha.BackendRiscv.Inter: the step of the MetricMinimalMMIO machine (any MMIOSpec, the FE310 one included) is conjunctive and never empty (item riscv-backend, first obligation).
   StepInter: the guaranteed postconditions of a step are closed under ARBITRARY intersection; and a step that holds at all has an outcome (no miracle).
   Proof: the machine's step is `free.interp` over a free term; the intersection law is proved for every free term by induction, from the law for one action (interpret_action of MinimalMMIO):
   every action either is deterministic (a register, the pc, a store, a load from memory) or quantifies over EVERY value the environment may answer (an MMIO read: `forall v, MMIOReadOK .. -> post v ..`),
   and a universal quantifier commutes with an intersection of postconditions. An uninitialised register has no environment answer in this model (getReg gives 0 for an absent register), so it adds nothing. *)
From Stdlib Require Import List ZArith.
From coqutil Require Import Map.Interface Word.Bitwidth.
From riscv.Spec Require Import Decode Machine Primitives MetricPrimitives.
From riscv.Platform Require Import RiscvMachine MetricRiscvMachine MinimalMMIO MetricMinimalMMIO MetricMaterializeRiscvProgram MaterializeRiscvProgram MetricLogging Memory.
From riscv.Utility Require Import Utility Monads FreeMonad.

Section FreeConj.
  Context {action : Type} {result : action -> Type} {state : Type}
    (ia : forall a : action, state -> (result a -> state -> Prop) -> Prop)
    (ia_weaken : forall a (p1 p2 : result a -> state -> Prop), (forall r s, p1 r s -> p2 r s) -> forall s, ia a s p1 -> ia a s p2)
    (ia_conj : forall a s (I : Type) (i0 : I) (P : I -> result a -> state -> Prop), (forall i, ia a s (P i)) -> ia a s (fun r s' => forall i, P i r s'))
    (ia_ne : forall a s (P : result a -> state -> Prop), ia a s P -> exists r s', P r s').

  Lemma interp_conj {T} (m : free.free action result T) (I : Type) (i0 : I) (Q : I -> T -> state -> Prop) :
    forall s, (forall i, free.interp ia m s (Q i)) -> free.interp ia m s (fun x s' => forall i, Q i x s').
  Proof.
    induction m as [a k IH | x]; intros s H.
    - assert (H' : forall i, ia a s (fun r s' => free.interp ia (k r) s' (Q i))) by (intros i; exact (H i)).
      change (ia a s (fun r s' => free.interp ia (k r) s' (fun x s'' => forall i, Q i x s''))).
      eapply (ia_weaken a); [|exact (ia_conj a s I i0 (fun i r s' => free.interp ia (k r) s' (Q i)) H')].
      intros r s' Hr. exact (IH r s' Hr).
    - rewrite free.interp_ret. intros i. pose proof (H i) as H'. rewrite free.interp_ret in H'. exact H'.
  Qed.

  Lemma interp_ne {T} (m : free.free action result T) (Q : T -> state -> Prop) :
    forall s, free.interp ia m s Q -> exists x s', Q x s'.
  Proof.
    induction m as [a k IH | x]; intros s H.
    - rewrite free.interp_act in H. destruct (ia_ne a s _ H) as (r & s' & Hr). exact (IH r s' Hr).
    - rewrite free.interp_ret in H. exists x, s. exact H.
  Qed.
End FreeConj.

Section MMIO.
  Context {width : Z} {BW : Bitwidth width}.
  Context {Mem : map.map (bits width) byte} {Registers : map.map Register (bits width)} {mmio_spec : MMIOSpec}.

  Lemma load_conj n c a (mach : RiscvMachine) (I : Type) (i0 : I) (P : I -> bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    (forall i, (c = Fetch -> isXAddr4 a mach.(getXAddrs)) /\
       match Memory.load_bytes n mach.(getMem) a with Some v => P i v mach | None => nonmem_load n c a mach (P i) end) ->
    (c = Fetch -> isXAddr4 a mach.(getXAddrs)) /\
       match Memory.load_bytes n mach.(getMem) a with Some v => (forall i, P i v mach) | None => nonmem_load n c a mach (fun v s => forall i, P i v s) end.
  Proof.
    intros H. split; [exact (proj1 (H i0))|].
    pose proof (fun i => proj2 (H i)) as H2. clear H.
    destruct (Memory.load_bytes n mach.(getMem) a) as [v|].
    - exact H2.
    - pose proof (H2 i0) as H0. unfold nonmem_load in *. destruct H0 as (A & B & C & _).
      refine (conj A (conj B (conj C _))). intros v hv i. exact (proj2 (proj2 (proj2 (H2 i))) v hv).
  Qed.

  Lemma store_conj n c a v (mach : RiscvMachine) (I : Type) (i0 : I) (P : I -> RiscvMachine -> Prop) :
    (forall i, store n c a v mach (P i)) -> store n c a v mach (fun s => forall i, P i s).
  Proof.
    intros H. unfold store in *. destruct (Memory.store_bytes n mach.(getMem) a v) as [m|].
    - intros i. exact (H i).
    - pose proof (H i0) as H0. unfold nonmem_store in *. destruct H0 as (A & B & _).
      refine (conj A (conj B _)). intros i. exact (proj2 (proj2 (H i))).
  Qed.

  Lemma interpret_action_conj a (mach : RiscvMachine) (I : Type) (i0 : I) (P : I -> primitive_result a -> RiscvMachine -> Prop) :
    (forall i, interpret_action a mach (P i) (fun _ => False)) -> interpret_action a mach (fun r s => forall i, P i r s) (fun _ => False).
  Proof.
    intros H. destruct a;
      first [ exact (load_conj 1 _ _ mach I i0 P H) | exact (load_conj 2 _ _ mach I i0 P H) | exact (load_conj 4 _ _ mach I i0 P H) | exact (load_conj 8 _ _ mach I i0 P H)
            | exact (store_conj 1 _ _ _ mach I i0 (fun i s => P i tt s) H) | exact (store_conj 2 _ _ _ mach I i0 (fun i s => P i tt s) H)
            | exact (store_conj 4 _ _ _ mach I i0 (fun i s => P i tt s) H) | exact (store_conj 8 _ _ _ mach I i0 (fun i s => P i tt s) H)
            | (cbn in H |- *; first [ (intros i; exact (H i)) | exact (H i0) ]) ].
  Qed.

  Lemma load_ne n c a (mach : RiscvMachine) (P : bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    ((c = Fetch -> isXAddr4 a mach.(getXAddrs)) /\
       match Memory.load_bytes n mach.(getMem) a with Some v => P v mach | None => nonmem_load n c a mach P end) -> exists v s, P v s.
  Proof.
    intros (_ & H). destruct (Memory.load_bytes n mach.(getMem) a) as [v|].
    - exists v, mach. exact H.
    - destruct H as (_ & _ & (v & hv) & H). exists v, (RiscvMachine.withLogItem (mmioLoadEvent a v) mach). exact (H v hv).
  Qed.

  Lemma store_ne n c a v (mach : RiscvMachine) (P : RiscvMachine -> Prop) : store n c a v mach P -> exists s, P s.
  Proof.
    unfold store. destruct (Memory.store_bytes n mach.(getMem) a v) as [m|]; intros H.
    - eexists. exact H.
    - destruct H as (_ & _ & H). eexists. exact H.
  Qed.

  Lemma store_ne' n c a v (mach : RiscvMachine) (P : unit -> RiscvMachine -> Prop) : store n c a v mach (P tt) -> exists (r : unit) s, P r s.
  Proof. intros H. destruct (store_ne n c a v mach _ H) as [s Hs]. exists tt, s. exact Hs. Qed.

  Lemma interpret_action_ne a (mach : RiscvMachine) (P : primitive_result a -> RiscvMachine -> Prop) :
    interpret_action a mach P (fun _ => False) -> exists r s', P r s'.
  Proof.
    intros H. destruct a.
    all: try exact (load_ne 1 _ _ mach P H).
    all: try exact (load_ne 2 _ _ mach P H).
    all: try exact (load_ne 4 _ _ mach P H).
    all: try exact (load_ne 8 _ _ mach P H).
    all: try exact (store_ne' 1 _ _ _ mach P H).
    all: try exact (store_ne' 2 _ _ _ mach P H).
    all: try exact (store_ne' 4 _ _ _ mach P H).
    all: try exact (store_ne' 8 _ _ _ mach P H).
    all: cbn in H; try (do 2 eexists; exact H); try destruct H.
  Qed.

  (* the metric wrapper of MetricMinimalMMIO *)
  Lemma interp_action_conj a (m : MetricRiscvMachine) (I : Type) (i0 : I) (P : I -> result a -> MetricRiscvMachine -> Prop) :
    (forall i, interp_action a m (P i)) -> interp_action a m (fun r s => forall i, P i r s).
  Proof.
    intros H. unfold interp_action in *.
    exact (interpret_action_conj (snd a) (getMachine m) I i0 (fun i r mach => P i r (mkMetricRiscvMachine mach (fst a (getMetrics m)))) H).
  Qed.

  Lemma interp_action_ne a (m : MetricRiscvMachine) (P : result a -> MetricRiscvMachine -> Prop) :
    interp_action a m P -> exists r s', P r s'.
  Proof.
    unfold interp_action. intros H. destruct (interpret_action_ne (snd a) (getMachine m) _ H) as (r & s & Hs). eauto.
  Qed.

  (* StepInter and the no-miracle law for the step of MetricMinimalMMIO, over every free term (so for run1 iset) *)
  Theorem mmio_step_inter {T} (c : free.free action result T) (m : MetricRiscvMachine) (I : Type) (i0 : I) (Q : I -> T -> MetricRiscvMachine -> Prop) :
    (forall i, Primitives.mcomp_sat (PrimitivesParams := MetricMinimalMMIOPrimitivesParams) c m (Q i)) ->
    Primitives.mcomp_sat (PrimitivesParams := MetricMinimalMMIOPrimitivesParams) c m (fun x s => forall i, Q i x s).
  Proof.
    cbn [Primitives.mcomp_sat MetricMinimalMMIOPrimitivesParams]. intros H.
    exact (interp_conj interp_action (fun a p1 p2 Hp s => interp_action_weaken_post a p1 p2 Hp s) interp_action_conj c I i0 Q m H).
  Qed.

  Theorem mmio_step_ne {T} (c : free.free action result T) (m : MetricRiscvMachine) (Q : T -> MetricRiscvMachine -> Prop) :
    Primitives.mcomp_sat (PrimitivesParams := MetricMinimalMMIOPrimitivesParams) c m Q -> exists x s, Q x s.
  Proof.
    cbn [Primitives.mcomp_sat MetricMinimalMMIOPrimitivesParams]. intros H.
    exact (interp_ne interp_action interp_action_ne c Q m H).
  Qed.
End MMIO.
