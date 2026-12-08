(* Alpha.BackendRiscv.Front (item wordir-to-bedrock2; architect:riscv-end-to-end (7), architect:wordir-access-in-image): the compiler from WordIR to bedrock2, one function per form, and the simulation of its expressions and commands against bedrock2's exec.
   The image is the array of words at the data base of the memory map (Boot.imageAt); a load of cell a is the word load at dataLo + 4a, a store likewise. Locals are the variables l<i>; the temporaries t<j> are fresh. EMin c a is the one primitive that would duplicate its operand (the test and the result both read it), so its operand goes through a temporary; every other primitive reads each operand once. *)
From Stdlib Require Import List ZArith String Lia Arith.
From Stdlib Require NArith.BinNat.
From Stdlib Require Import Strings.Ascii.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32 Map.Properties Byte.
From bedrock2 Require Import Syntax Semantics MetricLeakageSemantics MetricLogging.
From Alpha.Arch Require Import WordIR_units.WordIR__WordIR WordIR_units.WordIR__Access.
From Alpha.ArchKit Require Import WordIR_units.WordIR__WordFit.
From compiler Require Import SeparationLogic.
From Alpha.BackendRiscv Require Import MemMap Boot.
Local Open Scope string_scope.

(* the variable names: l<i> for the local i, t<j> for the temporary j, the number in unary *)
Fixpoint rep (n : nat) : string := match n with O => EmptyString | S k => String "'"%char (rep k) end.
Definition lv (i : nat) : string := String "l"%char (rep i).
Definition tv (j : nat) : string := String "t"%char (rep j).
Lemma rep_inj a : forall b, rep a = rep b -> a = b.
Proof. induction a as [|a IH]; intros [|b] H; cbn in H; try discriminate; [reflexivity|]. inversion H. f_equal. exact (IH _ H1). Qed.
Lemma lv_inj a b : lv a = lv b -> a = b. Proof. intros H. inversion H. exact (rep_inj _ _ H1). Qed.
Lemma tv_inj a b : tv a = tv b -> a = b. Proof. intros H. inversion H. exact (rep_inj _ _ H1). Qed.
Lemma lv_tv a b : lv a <> tv b. Proof. intros H. inversion H. Qed.

Definition lit (z : Z) : expr := expr.literal z.
(* the address of cell x: the data base plus four times x *)
Definition addrE (x : expr) : expr := expr.op bopname.add (lit dataLo) (expr.op bopname.mul (lit 4) x).

(* an expression compiles to a command (setting temporaries), the expression that reads its value, and the next free temporary: three functions of the expression and the first free temporary *)
Fixpoint tXn (e : Ex) (k : nat) : nat :=
  match e with
  | EK _ | EL _ => k
  | ELd a | ENot a => tXn a k
  | EAdd a b | EMul a b | EEq a b | ELt a b | ELe a b | EAnd a b | EOr a b => tXn b (tXn a k)
  | EMin _ a => S (tXn a k)
  | ESel a b x y => tXn y (tXn x (tXn b (tXn a k)))
  end.

Fixpoint tXx (e : Ex) (k : nat) : expr :=
  match e with
  | EK n => lit (Z.of_nat n)
  | EL i => expr.var (lv i)
  | ELd a => expr.load access_size.word (addrE (tXx a k))
  | EAdd a b => expr.op bopname.add (tXx a k) (tXx b (tXn a k))
  | EMul a b => expr.op bopname.mul (tXx a k) (tXx b (tXn a k))
  | EMin c a => expr.ite (expr.op bopname.ltu (expr.var (tv (tXn a k))) (lit (Z.of_nat c))) (expr.var (tv (tXn a k))) (lit (Z.of_nat c))
  | ESel a b x y => expr.ite (expr.op bopname.eq (tXx a k) (tXx b (tXn a k))) (tXx x (tXn b (tXn a k))) (tXx y (tXn x (tXn b (tXn a k))))
  | EEq a b => expr.op bopname.eq (tXx a k) (tXx b (tXn a k))
  | ELt a b => expr.op bopname.ltu (tXx a k) (tXx b (tXn a k))
  | ELe a b => expr.op bopname.eq (expr.op bopname.ltu (tXx b (tXn a k)) (tXx a k)) (lit 0)
  | ENot a => expr.op bopname.eq (tXx a k) (lit 0)
  | EAnd a b => expr.op bopname.and (expr.op bopname.ltu (lit 0) (tXx a k)) (expr.op bopname.ltu (lit 0) (tXx b (tXn a k)))
  | EOr a b => expr.op bopname.or (expr.op bopname.ltu (lit 0) (tXx a k)) (expr.op bopname.ltu (lit 0) (tXx b (tXn a k)))
  end.

Fixpoint tXp (e : Ex) (k : nat) : cmd :=
  match e with
  | EK _ | EL _ => cmd.skip
  | ELd a | ENot a => tXp a k
  | EAdd a b | EMul a b | EEq a b | ELt a b | ELe a b | EAnd a b | EOr a b => cmd.seq (tXp a k) (tXp b (tXn a k))
  | EMin _ a => cmd.seq (tXp a k) (cmd.set (tv (tXn a k)) (tXx a k))
  | ESel a b x y => cmd.seq (cmd.seq (tXp a k) (tXp b (tXn a k))) (cmd.seq (tXp x (tXn b (tXn a k))) (tXp y (tXn x (tXn b (tXn a k)))))
  end.

(* a command compiles likewise *)
Fixpoint tCn (c : Cm) (k : nat) : nat :=
  match c with
  | CSkip => k
  | CSet _ e => tXn e k
  | CSt a e => tXn e (tXn a k)
  | CSeq c1 c2 => tCn c2 (tCn c1 k)
  | CIf e c1 c2 => tCn c2 (tCn c1 (tXn e k))
  end.

Fixpoint tCc (c : Cm) (k : nat) : cmd :=
  match c with
  | CSkip => cmd.skip
  | CSet i e => cmd.seq (tXp e k) (cmd.set (lv i) (tXx e k))
  | CSt a e => cmd.seq (cmd.seq (tXp a k) (tXp e (tXn a k))) (cmd.store access_size.word (addrE (tXx a k)) (tXx e (tXn a k)))
  | CSeq c1 c2 => cmd.seq (tCc c1 k) (tCc c2 (tCn c1 k))
  | CIf e c1 c2 => cmd.seq (tXp e k) (cmd.cond (tXx e k) (tCc c1 (tXn e k)) (tCc c2 (tCn c1 (tXn e k))))
  end.

Section Sim.
  Local Notation word := (bits 32).
  Context {mem : map.map word byte} {locals : map.map string word} {locals_ok : map.ok locals}.

  (* the value of an expression is v at any leakage and metrics *)
  Definition Ev (m : mem) (l : locals) (x : expr) (v : word) : Prop :=
    forall k mc, exists k' mc', eval_expr m l x k mc = Some (v, k', mc').

  Lemma Ev_lit m l z : Ev m l (lit z) (bits.of_Z 32 z).
  Proof. intros k mc. eexists _, _. cbn [eval_expr]. reflexivity. Qed.
  Lemma Ev_var m l y v : map.get l y = Some v -> Ev m l (expr.var y) v.
  Proof. intros H k mc. eexists _, _. cbn [eval_expr]. rewrite H. reflexivity. Qed.
  Lemma Ev_load m l sz a av v : Ev m l a av -> Memory.load sz m av = Some v -> Ev m l (expr.load sz a) v.
  Proof. intros H Hl k mc. destruct (H k mc) as (k1 & mc1 & E). eexists _, _. cbn [eval_expr]. rewrite E, Hl. reflexivity. Qed.
  Lemma Ev_op m l o a b va vb : Ev m l a va -> Ev m l b vb -> Ev m l (expr.op o a b) (interp_binop o va vb).
  Proof.
    intros Ha Hb k mc. destruct (Ha k mc) as (k1 & mc1 & Ea). destruct (Hb k1 mc1) as (k2 & mc2 & Eb).
    eexists _, _. cbn [eval_expr]. rewrite Ea, Eb. reflexivity.
  Qed.
  Lemma Ev_ite m l c a b vc v : Ev m l c vc -> (vc = bits.of_Z 32 0 -> Ev m l b v) -> (vc <> bits.of_Z 32 0 -> Ev m l a v) -> Ev m l (expr.ite c a b) v.
  Proof.
    intros Hc Hb Ha k mc. destruct (Hc k mc) as (k1 & mc1 & Ec). cbn [eval_expr]. rewrite Ec.
    destruct (Zmod.eqb vc (bits.of_Z 32 0)) eqn:E.
    - apply Zmod.eqb_eq in E. apply Hb; exact E.
    - assert (vc <> bits.of_Z 32 0) as Hne by (intros ->; rewrite Zmod.eqb_refl in E; discriminate). apply Ha; exact Hne.
  Qed.

  (* the variables an expression reads *)
  Fixpoint varsE (x : expr) : list string :=
    match x with
    | expr.literal _ => nil | expr.var y => [y]
    | expr.load _ a => varsE a | expr.inlinetable _ _ a => varsE a | expr.op1 _ a => varsE a
    | expr.op _ a b => varsE a ++ varsE b | expr.ite c a b => varsE c ++ varsE a ++ varsE b
    end.

  Lemma eval_ext m (l1 l2 : locals) x : (forall y, In y (varsE x) -> map.get l2 y = map.get l1 y) ->
    forall k mc, eval_expr m l2 x k mc = eval_expr m l1 x k mc.
  Proof.
    induction x as [v|y|sz a IH|sz t a IH|o a IH|o a IHa b IHb|c IHc a IHa b IHb]; intros Hy k mc; cbn [varsE] in Hy; cbn [eval_expr].
    - reflexivity.
    - rewrite (Hy y (or_introl eq_refl)). reflexivity.
    - rewrite (IH Hy). reflexivity.
    - rewrite (IH Hy). reflexivity.
    - rewrite (IH Hy). reflexivity.
    - rewrite (IHa (fun y H => Hy y (in_or_app _ _ _ (or_introl H)))).
      destruct (eval_expr m l1 a k mc) as [[[va ka] mca]|]; [|reflexivity].
      rewrite (IHb (fun y H => Hy y (in_or_app _ _ _ (or_intror H)))). reflexivity.
    - rewrite (IHc (fun y H => Hy y (in_or_app _ _ _ (or_introl H)))).
      destruct (eval_expr m l1 c k mc) as [[[vc k'] mc']|]; [|reflexivity].
      destruct (Zmod.eqb vc (bits.of_Z 32 0)).
      + apply IHb. intros y H. apply Hy. apply in_or_app. right. apply in_or_app. right. exact H.
      + apply IHa. intros y H. apply Hy. apply in_or_app. right. apply in_or_app. left. exact H.
  Qed.

  Lemma Ev_ext m (l1 l2 : locals) x v : (forall y, In y (varsE x) -> map.get l2 y = map.get l1 y) -> Ev m l1 x v -> Ev m l2 x v.
  Proof. intros Hy He k mc. destruct (He k mc) as (k' & mc' & E). eexists _, _. rewrite (eval_ext m l1 l2 x Hy). exact E. Qed.

  (* the word of a number, and the number of a word below 2^32 *)
  Definition small (n : nat) : Prop := (Z.of_nat n < 4294967296)%Z.
  Definition wn (n : nat) : word := bits.of_Z 32 (Z.of_nat n).
  Lemma p32z : (2 ^ 32 = 4294967296)%Z. Proof. reflexivity. Qed.
  Lemma uns_wn n : small n -> Zmod.unsigned (wn n) = Z.of_nat n.
  Proof. intros H. unfold wn. apply bits.unsigned_of_Z_small. unfold small in H. rewrite p32z. lia. Qed.
  Lemma wn_inj a b : small a -> small b -> wn a = wn b -> a = b.
  Proof. intros Ha Hb H. apply (f_equal Zmod.unsigned) in H. rewrite !uns_wn in H by assumption. lia. Qed.
  Lemma wn_add a b : Zmod.add (wn a) (wn b) = wn (a + b).
  Proof. apply Zmod.unsigned_inj. unfold wn. rewrite bits.unsigned_add, !bits.unsigned_of_Z, Nat2Z.inj_add. symmetry. apply Z.add_mod. rewrite p32z. discriminate. Qed.
  Lemma wn_mul a b : Zmod.mul (wn a) (wn b) = wn (a * b).
  Proof. apply Zmod.unsigned_inj. unfold wn. rewrite bits.unsigned_mul, !bits.unsigned_of_Z, Nat2Z.inj_mul. symmetry. apply Z.mul_mod. rewrite p32z. discriminate. Qed.
  Lemma op_add a b : interp_binop bopname.add (wn a) (wn b) = wn (a + b). Proof. exact (wn_add a b). Qed.
  Lemma op_mul a b : interp_binop bopname.mul (wn a) (wn b) = wn (a * b). Proof. exact (wn_mul a b). Qed.
  Lemma op_eq a b : small a -> small b -> interp_binop bopname.eq (wn a) (wn b) = wn (b2n (Nat.eqb a b)).
  Proof.
    intros Ha Hb. cbn [interp_binop]. destruct (Zmod.eqb (wn a) (wn b)) eqn:E.
    - apply Zmod.eqb_eq in E. apply wn_inj in E; [|assumption|assumption]. subst. rewrite Nat.eqb_refl. reflexivity.
    - destruct (Nat.eqb_spec a b) as [->|ne]; [rewrite Zmod.eqb_refl in E; discriminate|reflexivity].
  Qed.
  Lemma ltu_wn a b : small a -> small b -> Semantics.ltu (wn a) (wn b) = Nat.ltb a b.
  Proof.
    intros Ha Hb. unfold Semantics.ltu. rewrite !uns_wn by assumption.
    destruct (Z.ltb_spec (Z.of_nat a) (Z.of_nat b)) as [H|H]; destruct (Nat.ltb_spec a b) as [H'|H']; try lia; reflexivity.
  Qed.
  Lemma op_ltu a b : small a -> small b -> interp_binop bopname.ltu (wn a) (wn b) = wn (b2n (Nat.ltb a b)).
  Proof.
    intros Ha Hb. cbn [interp_binop]. rewrite (ltu_wn a b Ha Hb). destruct (Nat.ltb a b); reflexivity.
  Qed.
  Lemma op_and (p q : bool) : interp_binop bopname.and (wn (b2n p)) (wn (b2n q)) = wn (b2n (p && q)).
  Proof. destruct p, q; vm_compute; reflexivity. Qed.
  Lemma op_or (p q : bool) : interp_binop bopname.or (wn (b2n p)) (wn (b2n q)) = wn (b2n (p || q)).
  Proof. destruct p, q; vm_compute; reflexivity. Qed.

  Context {mem_ok : map.ok mem}.
  Lemma bpw4 : SeparationLogic.bytes_per_word (width := 32) = 4%Z. Proof. vm_compute. reflexivity. Qed.

  Lemma addr_val n : interp_binop bopname.add (bits.of_Z 32 dataLo) (interp_binop bopname.mul (bits.of_Z 32 4) (wn n)) = Zmod.add dataBase (bits.of_Z 32 (Z.of_nat n * SeparationLogic.bytes_per_word (width := 32))).
  Proof.
    rewrite bpw4. cbn [interp_binop]. unfold dataBase, wn. apply Zmod.unsigned_inj.
    rewrite !bits.unsigned_add, !bits.unsigned_mul, !bits.unsigned_of_Z. rewrite p32z. rewrite <- (Z.mul_mod 4 (Z.of_nat n) 4294967296) by discriminate. rewrite (Z.mul_comm 4). reflexivity.
  Qed.

  Lemma load_cell (img : list nat) (m : mem) (n : nat) :
    imageAt (map wn img) m -> (n < length img)%nat ->
    Memory.load access_size.word m (Zmod.add dataBase (bits.of_Z 32 (Z.of_nat n * SeparationLogic.bytes_per_word (width := 32)))) = Some (wn (nth n img 0%nat)).
  Proof.
    intros H Hn. eapply load_from_word_array; [exact (with_emp_True _ m H)| |lia].
    rewrite Nat2Z.id, nth_error_map. rewrite (nth_error_nth' img 0%nat Hn). reflexivity.
  Qed.

  Lemma Ev_cell (img : list nat) (m : mem) (l : locals) (x : expr) (n : nat) :
    imageAt (map wn img) m -> (n < length img)%nat -> Ev m l x (wn n) -> Ev m l (expr.load access_size.word (addrE x)) (wn (nth n img 0%nat)).
  Proof.
    intros H Hn Hx. eapply Ev_load; [|exact (load_cell img m n H Hn)]. rewrite <- addr_val.
    unfold addrE. apply Ev_op; [apply Ev_lit|]. apply Ev_op; [apply Ev_lit|exact Hx].
  Qed.

  (* the locals an expression reads *)
  Fixpoint lE (e : Ex) : list nat :=
    match e with
    | EK _ => nil | EL i => [i] | ELd a | ENot a | EMin _ a => lE a
    | EAdd a b | EMul a b | EEq a b | ELt a b | ELe a b | EAnd a b | EOr a b => lE a ++ lE b
    | ESel a b x y => lE a ++ lE b ++ lE x ++ lE y
    end.

  (* the variables of an expression are locals of U or temporaries below k *)
  Definition VarsOK (U : list nat) (k : nat) (x : expr) : Prop :=
    forall y, In y (varsE x) -> (exists i, y = lv i /\ In i U) \/ (exists j, y = tv j /\ (j < k)%nat).
  Lemma VarsOK_mono U U' k k' x : incl U U' -> (k <= k')%nat -> VarsOK U k x -> VarsOK U' k' x.
  Proof. intros HU Hk H y Hy. destruct (H y Hy) as [(i & -> & Hi)|(j & -> & Hj)]; [left; exists i; split; [reflexivity|apply HU; exact Hi]|right; exists j; split; [reflexivity|lia]]. Qed.
  Lemma VarsOK_mono' U U' k k' x : VarsOK U k x -> incl U U' -> (k <= k')%nat -> VarsOK U' k' x.
  Proof. intros H HU Hk. exact (VarsOK_mono U U' k k' x HU Hk H). Qed.
  Lemma VarsOK_op U k o x y : VarsOK U k x -> VarsOK U k y -> VarsOK U k (expr.op o x y).
  Proof. intros Hx Hy z Hz. cbn [varsE] in Hz. apply in_app_or in Hz. destruct Hz as [Hz|Hz]; [exact (Hx z Hz)|exact (Hy z Hz)]. Qed.
  Lemma VarsOK_ite U k c x y : VarsOK U k c -> VarsOK U k x -> VarsOK U k y -> VarsOK U k (expr.ite c x y).
  Proof. intros Hc Hx Hy z Hz. cbn [varsE] in Hz. apply in_app_or in Hz. destruct Hz as [Hz|Hz]; [exact (Hc z Hz)|]. apply in_app_or in Hz. destruct Hz as [Hz|Hz]; [exact (Hx z Hz)|exact (Hy z Hz)]. Qed.
  Lemma VarsOK_lit U k z : VarsOK U k (lit z). Proof. intros y Hy. destruct Hy. Qed.
  Lemma VarsOK_tmp U k j : (j < k)%nat -> VarsOK U k (expr.var (tv j)). Proof. intros Hj y Hy. destruct Hy as [<-|[]]. right. exists j. split; [reflexivity|exact Hj]. Qed.

  Lemma tXn_mono e : forall k, (k <= tXn e k)%nat.
  Proof.
    induction e as [n|i|a IH|a IHa b IHb|a IHa b IHb|c a IH|a IHa b IHb x IHx y IHy|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IH|a IHa b IHb|a IHa b IHb]; intros k; cbn [tXn]; try lia.
    - exact (IH k).
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
    - pose proof (IH k). lia.
    - pose proof (IHa k). pose proof (IHb (tXn a k)). pose proof (IHx (tXn b (tXn a k))). pose proof (IHy (tXn x (tXn b (tXn a k)))). lia.
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
    - exact (IH k).
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
    - pose proof (IHa k). pose proof (IHb (tXn a k)). lia.
  Qed.

  (* the variables of the value of a sub-expression stay in the larger set and below the larger counter *)
  Lemma vsub e k K U : (forall k0, VarsOK (lE e) (tXn e k0) (tXx e k0)) -> incl (lE e) U -> (tXn e k <= K)%nat -> VarsOK U K (tXx e k).
  Proof. intros H Hi Hk. exact (VarsOK_mono' _ _ _ _ _ (H k) Hi Hk). Qed.

  Lemma tXx_vars e : forall k, VarsOK (lE e) (tXn e k) (tXx e k).
  Proof.
    induction e as [n|i|a IH|a IHa b IHb|a IHa b IHb|c a IH|a IHa b IHb x IHx y IHy|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IH|a IHa b IHb|a IHa b IHb]; intros k; cbn [tXx tXn lE].
    - apply VarsOK_lit.
    - intros y Hy. destruct Hy as [<-|[]]. left. exists i. split; [reflexivity|left; reflexivity].
    - intros y Hy. cbn [varsE] in Hy. exact (IH k y Hy).
    - apply VarsOK_op; [apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]|apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]].
    - apply VarsOK_op; [apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]|apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]].
    - apply VarsOK_ite; [apply VarsOK_op; [apply VarsOK_tmp; lia|apply VarsOK_lit]|apply VarsOK_tmp; lia|apply VarsOK_lit].
    - pose proof (tXn_mono a k) as M1. pose proof (tXn_mono b (tXn a k)) as M2. pose proof (tXn_mono x (tXn b (tXn a k))) as M3. pose proof (tXn_mono y (tXn x (tXn b (tXn a k)))) as M4.
      apply VarsOK_ite; [apply VarsOK_op|..].
      + apply (vsub a k _ _ IHa); [intros z Hz; rewrite !in_app_iff; tauto|lia].
      + apply (vsub b _ _ _ IHb); [intros z Hz; rewrite !in_app_iff; tauto|lia].
      + apply (vsub x _ _ _ IHx); [intros z Hz; rewrite !in_app_iff; tauto|lia].
      + apply (vsub y _ _ _ IHy); [intros z Hz; rewrite !in_app_iff; tauto|lia].
    - apply VarsOK_op; [apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]|apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]].
    - apply VarsOK_op; [apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]|apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]].
    - apply VarsOK_op; [apply VarsOK_op; [apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]|apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]]|apply VarsOK_lit].
    - apply VarsOK_op; [exact (IH k)|apply VarsOK_lit].
    - apply VarsOK_op; [apply VarsOK_op; [apply VarsOK_lit|apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]]|apply VarsOK_op; [apply VarsOK_lit|apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]]].
    - apply VarsOK_op; [apply VarsOK_op; [apply VarsOK_lit|apply (vsub a k _ _ IHa); [intros z Hz; apply in_or_app; left; exact Hz|apply tXn_mono]]|apply VarsOK_op; [apply VarsOK_lit|apply (vsub b _ _ _ IHb); [intros z Hz; apply in_or_app; right; exact Hz|apply le_n]]].
  Qed.

  (* the locals after a prelude: the same, but for the temporaries k to k1 *)
  Definition Lag (k k1 : nat) (l0 l : locals) : Prop :=
    forall y, (forall j, (k <= j)%nat -> (j < k1)%nat -> y <> tv j) -> map.get l y = map.get l0 y.
  Lemma Lag_refl k l : Lag k k l l. Proof. intros y _. reflexivity. Qed.
  Lemma Lag_trans k k1 k2 l0 l1 l2 : (k <= k1)%nat -> (k1 <= k2)%nat -> Lag k k1 l0 l1 -> Lag k1 k2 l1 l2 -> Lag k k2 l0 l2.
  Proof.
    intros Hk Hk2 H1 H2 y Hy. rewrite (H2 y), (H1 y); [reflexivity| |].
    - intros j Hj Hj1. apply Hy; lia.
    - intros j Hj Hj1. apply Hy; lia.
  Qed.
  Lemma Lag_lv k k1 l0 l i : Lag k k1 l0 l -> map.get l (lv i) = map.get l0 (lv i).
  Proof. intros H. apply H. intros j _ _ E. exact (lv_tv _ _ E). Qed.
  Lemma Lag_stable U k1 k2 l1 l2 x : Lag k1 k2 l1 l2 -> VarsOK U k1 x -> forall y, In y (varsE x) -> map.get l2 y = map.get l1 y.
  Proof.
    intros Hl Hv y Hy. destruct (Hv y Hy) as [(i & -> & _)|(j & -> & Hj)]; [exact (Lag_lv _ _ _ _ _ Hl)|].
    apply Hl. intros j' Hj' _ E. apply tv_inj in E. lia.
  Qed.

  Context {ext_spec : LeakageSemantics.ExtSpec} (funs : Semantics.env) {pick_sp : LeakageSemantics.PickSp}.

  Lemma exec_seq_cps c1 c2 k t m l mc post :
    exec funs c1 k t m l mc (fun k' t' m' l' mc' => exec funs c2 k' t' m' l' mc' post) -> exec funs (cmd.seq c1 c2) k t m l mc post.
  Proof. intros H. eapply exec.seq; [exact H|]. intros k' t' m' l' mc' Hm. exact Hm. Qed.

  (* the simulation of an expression: its prelude runs and leaves an expression that evaluates to the value of the expression *)
  Definition TXexec (e : Ex) : Prop :=
    forall k k0 t m0 l0 mc0 (img : list nat) (lc : Loc) (U : list nat) post,
      imageAt (map wn img) m0 -> (forall i, In i U -> map.get l0 (lv i) = Some (wn (lc i))) -> incl (lE e) U ->
      valE (Wof 32) img lc e -> accE img lc e ->
      (forall k' t' m' l' mc', t' = t -> m' = m0 -> Lag k (tXn e k) l0 l' -> Ev m0 l' (tXx e k) (wn (exE img lc e)) -> post k' t' m' l' mc') ->
      exec funs (tXp e k) k0 t m0 l0 mc0 post.

  Lemma TX_const e x : (forall k, tXp e k = cmd.skip) -> (forall k, tXn e k = k) -> (forall k, tXx e k = x) ->
    (forall m l img lc, Ev m l x (wn (exE img lc e))) -> TXexec e.
  Proof.
    intros Hp Hn Hx HE k k0 t m0 l0 mc0 img lc U post _ _ _ _ _ Hpost. rewrite Hp. apply exec.skip.
    apply Hpost; [reflexivity|reflexivity| |]. - rewrite Hn. apply Lag_refl. - rewrite Hx. apply HE.
  Qed.

  Lemma Wof32 : Wof 32 = 4294967296%N. Proof. vm_compute. reflexivity. Qed.
  Lemma valE_small W img lc e : W = Wof 32 -> valE W img lc e -> small (exE img lc e).
  Proof.
    intros -> H. destruct e; cbn [valE] in H; destruct H as [H _]; unfold small; rewrite Wof32 in H; lia.
  Qed.

  Lemma TX_bin ea eb (mk : expr -> expr -> expr) (f : word -> word -> word) (g : nat -> nat -> nat) :
    TXexec ea -> TXexec eb ->
    (forall m l x y va vb, Ev m l x va -> Ev m l y vb -> Ev m l (mk x y) (f va vb)) ->
    (forall a b, small a -> small b -> f (wn a) (wn b) = wn (g a b)) ->
    forall k k0 t m0 l0 mc0 img lc U post,
      imageAt (map wn img) m0 -> (forall i, In i U -> map.get l0 (lv i) = Some (wn (lc i))) -> incl (lE ea ++ lE eb) U ->
      valE (Wof 32) img lc ea -> valE (Wof 32) img lc eb -> accE img lc ea -> accE img lc eb ->
      (forall k' t' m' l' mc', t' = t -> m' = m0 -> Lag k (tXn eb (tXn ea k)) l0 l' ->
         Ev m0 l' (mk (tXx ea k) (tXx eb (tXn ea k))) (wn (g (exE img lc ea) (exE img lc eb))) -> post k' t' m' l' mc') ->
      exec funs (cmd.seq (tXp ea k) (tXp eb (tXn ea k))) k0 t m0 l0 mc0 post.
  Proof.
    intros IHa IHb Hmk Hf k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hva Hvb Haa Hab Hpost.
    apply exec_seq_cps. eapply IHa; [exact Himg|exact HL|intros z Hz; apply Hinc; apply in_or_app; left; exact Hz|exact Hva|exact Haa|].
    intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Eva. subst t1 m1.
    eapply IHb; [exact Himg| |intros z Hz; apply Hinc; apply in_or_app; right; exact Hz|exact Hvb|exact Hab|].
    { intros i Hi. rewrite (Lag_lv _ _ _ _ _ Lag1). apply HL. exact Hi. }
    intros k2 t2 m2 l2 mc2 Ht Hm Lag2 Evb. subst t2 m2.
    apply Hpost; [reflexivity|reflexivity| |].
    - eapply Lag_trans; [apply tXn_mono|apply tXn_mono|exact Lag1|exact Lag2].
    - rewrite <- (Hf _ _ (valE_small _ _ _ _ eq_refl Hva) (valE_small _ _ _ _ eq_refl Hvb)).
      apply Hmk; [|exact Evb].
      eapply Ev_ext; [exact (Lag_stable _ _ _ _ _ _ Lag2 (tXx_vars ea k))|exact Eva].
  Qed.

  Lemma small_b2n b : small (b2n b). Proof. unfold small. destruct b; cbn; lia. Qed.
  Lemma small0 : small 0. Proof. unfold small. cbn. lia. Qed.
  Lemma wn0 : bits.of_Z 32 0 = wn 0. Proof. reflexivity. Qed.
  Lemma lt0 a : (0 <? a)%nat = negb (Nat.eqb a 0). Proof. destruct a; reflexivity. Qed.

  Lemma op_not a : small a -> interp_binop bopname.eq (wn a) (bits.of_Z 32 0) = wn (b2n (Nat.eqb a 0)).
  Proof. intros H. rewrite wn0. apply op_eq; [exact H|]. unfold small. cbn. lia. Qed.

  Lemma TX_sel ea eb ex ey : TXexec ea -> TXexec eb -> TXexec ex -> TXexec ey ->
    forall k k0 t m0 l0 mc0 img lc U post,
      imageAt (map wn img) m0 -> (forall i, In i U -> map.get l0 (lv i) = Some (wn (lc i))) -> incl (lE ea ++ lE eb ++ lE ex ++ lE ey) U ->
      valE (Wof 32) img lc ea -> valE (Wof 32) img lc eb -> valE (Wof 32) img lc ex -> valE (Wof 32) img lc ey ->
      accE img lc ea -> accE img lc eb -> accE img lc ex -> accE img lc ey ->
      (forall k' t' m' l' mc', t' = t -> m' = m0 -> Lag k (tXn ey (tXn ex (tXn eb (tXn ea k)))) l0 l' ->
         Ev m0 l' (expr.ite (expr.op bopname.eq (tXx ea k) (tXx eb (tXn ea k))) (tXx ex (tXn eb (tXn ea k))) (tXx ey (tXn ex (tXn eb (tXn ea k)))))
            (wn (if Nat.eqb (exE img lc ea) (exE img lc eb) then exE img lc ex else exE img lc ey)) -> post k' t' m' l' mc') ->
      exec funs (cmd.seq (cmd.seq (tXp ea k) (tXp eb (tXn ea k))) (cmd.seq (tXp ex (tXn eb (tXn ea k))) (tXp ey (tXn ex (tXn eb (tXn ea k)))))) k0 t m0 l0 mc0 post.
  Proof.
    intros IHa IHb IHx IHy k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hva Hvb Hvx Hvy Haa Hab Hax Hay Hpost.
    apply exec_seq_cps. apply exec_seq_cps.
    eapply IHa; [exact Himg|exact HL|intros z Hz; apply Hinc; rewrite !in_app_iff; tauto|exact Hva|exact Haa|].
    intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Eva. subst t1 m1.
    eapply IHb; [exact Himg|intros i Hi; rewrite (Lag_lv _ _ _ _ _ Lag1); apply HL; exact Hi|intros z Hz; apply Hinc; rewrite !in_app_iff; tauto|exact Hvb|exact Hab|].
    intros k2 t2 m2 l2 mc2 Ht Hm Lag2 Evb. subst t2 m2.
    apply exec_seq_cps.
    eapply IHx; [exact Himg|intros i Hi; rewrite (Lag_lv _ _ _ _ _ Lag2), (Lag_lv _ _ _ _ _ Lag1); apply HL; exact Hi|intros z Hz; apply Hinc; rewrite !in_app_iff; tauto|exact Hvx|exact Hax|].
    intros k3 t3 m3 l3 mc3 Ht Hm Lag3 Evx. subst t3 m3.
    eapply IHy; [exact Himg|intros i Hi; rewrite (Lag_lv _ _ _ _ _ Lag3), (Lag_lv _ _ _ _ _ Lag2), (Lag_lv _ _ _ _ _ Lag1); apply HL; exact Hi|intros z Hz; apply Hinc; rewrite !in_app_iff; tauto|exact Hvy|exact Hay|].
    intros k4 t4 m4 l4 mc4 Ht Hm Lag4 Evy. subst t4 m4.
    pose proof (tXn_mono ea k) as M1. pose proof (tXn_mono eb (tXn ea k)) as M2. pose proof (tXn_mono ex (tXn eb (tXn ea k))) as M3. pose proof (tXn_mono ey (tXn ex (tXn eb (tXn ea k)))) as M4.
    assert (L34 : Lag (tXn eb (tXn ea k)) (tXn ey (tXn ex (tXn eb (tXn ea k)))) l2 l4) by (eapply Lag_trans; [exact M3|exact M4|exact Lag3|exact Lag4]).
    assert (L24 : Lag (tXn ea k) (tXn ey (tXn ex (tXn eb (tXn ea k)))) l1 l4) by (eapply Lag_trans; [exact M2|lia|exact Lag2|exact L34]).
    apply Hpost; [reflexivity|reflexivity| |].
    - eapply Lag_trans; [exact M1|lia|exact Lag1|]. eapply Lag_trans; [exact M2|lia|exact Lag2|]. eapply Lag_trans; [exact M3|lia|exact Lag3|exact Lag4].
    - assert (Ea : Ev m0 l4 (tXx ea k) (wn (exE img lc ea))) by (eapply Ev_ext; [exact (Lag_stable _ _ _ _ _ _ L24 (tXx_vars ea k))|exact Eva]).
      assert (Eb : Ev m0 l4 (tXx eb (tXn ea k)) (wn (exE img lc eb))) by (eapply Ev_ext; [exact (Lag_stable _ _ _ _ _ _ L34 (tXx_vars eb (tXn ea k)))|exact Evb]).
      assert (Ex : Ev m0 l4 (tXx ex (tXn eb (tXn ea k))) (wn (exE img lc ex))) by (eapply Ev_ext; [exact (Lag_stable _ _ _ _ _ _ Lag4 (tXx_vars ex (tXn eb (tXn ea k))))|exact Evx]).
      pose proof (valE_small _ _ _ _ eq_refl Hva) as Sa. pose proof (valE_small _ _ _ _ eq_refl Hvb) as Sb.
      eapply Ev_ite.
      + apply Ev_op; [exact Ea|exact Eb].
      + intros Hz. rewrite (op_eq _ _ Sa Sb), wn0 in Hz. apply wn_inj in Hz; [|apply small_b2n|exact small0].
        destruct (Nat.eqb (exE img lc ea) (exE img lc eb)) eqn:E; [cbn in Hz; discriminate|exact Evy].
      + intros Hz. destruct (Nat.eqb (exE img lc ea) (exE img lc eb)) eqn:E; [exact Ex|].
        exfalso. apply Hz. rewrite (op_eq _ _ Sa Sb), E. reflexivity.
  Qed.

  Lemma tX_exec e : TXexec e.
  Proof.
    induction e as [n|i|a IH|a IHa b IHb|a IHa b IHb|c a IH|a IHa b IHb x IHx y IHy|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IH|a IHa b IHb|a IHa b IHb].
    - apply (TX_const (EK n) (lit (Z.of_nat n))); try reflexivity. intros m l img lc. apply Ev_lit.
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp]. apply exec.skip.
      apply Hpost; [reflexivity|reflexivity|apply Lag_refl|]. cbn [tXx exE]. apply Ev_var. apply HL. apply Hinc. left. reflexivity.
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp]. cbn [valE accE] in Hv, Ha. destruct Hv as [_ Hv]. destruct Ha as [Ha Hlt].
      eapply IH; [exact Himg|exact HL|exact Hinc|exact Hv|exact Ha|].
      intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Ev1. subst t1 m1. apply Hpost; [reflexivity|reflexivity|exact Lag1|].
      cbn [tXx exE]. apply Ev_cell; [exact Himg|exact Hlt|exact Ev1].
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.add x y) (interp_binop bopname.add) Nat.add IHa IHb); [|exact (fun a b _ _ => op_add a b)|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; assumption.
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.mul x y) (interp_binop bopname.mul) Nat.mul IHa IHb); [|exact (fun a b _ _ => op_mul a b)|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; assumption.
    - (* EMin *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hc Hv]].
      apply exec_seq_cps. eapply IH; [exact Himg|exact HL|exact Hinc|exact Hv|exact Ha|].
      intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Ev1. subst t1 m1.
      destruct (Ev1 k1 mc1) as (kk & mcc & E).
      eapply exec.set; [exact E|].
      apply Hpost; [reflexivity|reflexivity| |].
      + intros y Hy. cbn [tXn] in Hy. rewrite map.get_put_dec. destruct (String.eqb_spec (tv (tXn a k)) y) as [e|ne].
        * exfalso. exact (Hy (tXn a k) (tXn_mono a k) (Nat.lt_succ_diag_r _) (eq_sym e)).
        * apply Lag1. intros j Hj Hj1 Ey. apply (Hy j Hj ltac:(lia) Ey).
      + set (e := exE img lc a) in *. set (lp := map.put l1 (tv (tXn a k)) (wn e)). change (exE img lc (EMin c a)) with (Nat.min c e).
        assert (Hvar : map.get lp (tv (tXn a k)) = Some (wn e)) by (subst lp; apply map.get_put_same).
        assert (Hcs : small c) by (unfold small; rewrite Wof32 in Hc; lia).
        assert (Hes : small e) by exact (valE_small _ _ _ _ eq_refl Hv).
        eapply Ev_ite.
        * apply Ev_op; [apply Ev_var; exact Hvar|apply Ev_lit].
        * intros Hz. cbn [interp_binop] in Hz. change (bits.of_Z 32 (Z.of_nat c)) with (wn c) in Hz. change (bits.of_Z 32 0) with (wn 0) in Hz. 
          assert (Hlt : Semantics.ltu (wn e) (wn c) = false) by (destruct (Semantics.ltu (wn e) (wn c)) eqn:El; [exfalso; apply (f_equal Zmod.unsigned) in Hz; vm_compute in Hz; discriminate|reflexivity]).
          rewrite (ltu_wn _ _ Hes Hcs) in Hlt. apply Nat.ltb_ge in Hlt. rewrite (Nat.min_l _ _ Hlt). apply Ev_lit.
        * intros Hz. cbn [interp_binop] in Hz. change (bits.of_Z 32 (Z.of_nat c)) with (wn c) in Hz. change (bits.of_Z 32 0) with (wn 0) in Hz.
          assert (Hlt : Semantics.ltu (wn e) (wn c) = true) by (destruct (Semantics.ltu (wn e) (wn c)) eqn:El; [reflexivity|exfalso; apply Hz; reflexivity]).
          rewrite (ltu_wn _ _ Hes Hcs) in Hlt. apply Nat.ltb_lt in Hlt. rewrite (Nat.min_r _ _ (Nat.lt_le_incl _ _ Hlt)). apply Ev_var. exact Hvar.
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva [Hvb [Hvx Hvy]]]]. destruct Ha as [Haa [Hab [Hax Hay]]].
      eapply TX_sel; [exact IHa|exact IHb|exact IHx|exact IHy|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Hvx|exact Hvy|exact Haa|exact Hab|exact Hax|exact Hay|exact Hpost].
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.eq x y) (interp_binop bopname.eq) (fun a b => b2n (Nat.eqb a b)) IHa IHb); [|exact op_eq|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; assumption.
    - intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.ltu x y) (interp_binop bopname.ltu) (fun a b => b2n (Nat.ltb a b)) IHa IHb); [|exact op_ltu|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; assumption.
    - (* ELe *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.eq (expr.op bopname.ltu y x) (lit 0)) (fun va vb => interp_binop bopname.eq (interp_binop bopname.ltu vb va) (bits.of_Z 32 0)) (fun a b => b2n (Nat.leb a b)) IHa IHb); [|intros p q Hp Hq; rewrite (op_ltu q p Hq Hp), wn0, (op_eq (b2n (Nat.ltb q p)) 0 (small_b2n _) small0); f_equal; destruct (Nat.ltb_spec q p), (Nat.leb_spec p q); try lia; reflexivity|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; [apply Ev_op; assumption|apply Ev_lit].
    - (* ENot *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp]. cbn [valE accE lE] in *. destruct Hv as [_ Hv].
      eapply IH; [exact Himg|exact HL|exact Hinc|exact Hv|exact Ha|].
      intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Ev1. subst t1 m1. apply Hpost; [reflexivity|reflexivity|exact Lag1|].
      cbn [tXx exE]. rewrite <- (op_not _ (valE_small _ _ _ _ eq_refl Hv)). apply Ev_op; [exact Ev1|apply Ev_lit].
    - (* EAnd *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.and (expr.op bopname.ltu (lit 0) x) (expr.op bopname.ltu (lit 0) y)) (fun va vb => interp_binop bopname.and (interp_binop bopname.ltu (bits.of_Z 32 0) va) (interp_binop bopname.ltu (bits.of_Z 32 0) vb)) (fun a b => b2n (negb (Nat.eqb a 0) && negb (Nat.eqb b 0))) IHa IHb); [|intros p q Hp Hq; rewrite wn0, (op_ltu 0 p small0 Hp), (op_ltu 0 q small0 Hq), op_and, !lt0; reflexivity|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; apply Ev_op; try apply Ev_lit; assumption.
    - (* EOr *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc Hv Ha Hpost. cbn [tXp tXn tXx exE]. cbn [valE accE lE] in *. destruct Hv as [_ [Hva Hvb]]. destruct Ha as [Haa Hab].
      eapply (TX_bin a b (fun x y => expr.op bopname.or (expr.op bopname.ltu (lit 0) x) (expr.op bopname.ltu (lit 0) y)) (fun va vb => interp_binop bopname.or (interp_binop bopname.ltu (bits.of_Z 32 0) va) (interp_binop bopname.ltu (bits.of_Z 32 0) vb)) (fun a b => b2n (negb (Nat.eqb a 0) || negb (Nat.eqb b 0))) IHa IHb); [|intros p q Hp Hq; rewrite wn0, (op_ltu 0 p small0 Hp), (op_ltu 0 q small0 Hq), op_or, !lt0; reflexivity|exact Himg|exact HL|exact Hinc|exact Hva|exact Hvb|exact Haa|exact Hab|exact Hpost].
      intros m l x y va vb Hx Hy. apply Ev_op; apply Ev_op; try apply Ev_lit; assumption.
  Qed.

  (* the store of a cell *)
  Lemma nth_error_setNth (img : list nat) n v j : (n < length img)%nat ->
    nth_error (setNth n v img) j = if Nat.eqb j n then Some v else nth_error img j.
  Proof.
    intros Hn. unfold setNth. destruct (Nat.lt_trichotomy j n) as [H|[H|H]].
    - rewrite (proj2 (Nat.eqb_neq j n) ltac:(lia)). rewrite nth_error_app1 by (rewrite length_firstn; lia). rewrite nth_error_firstn. destruct (Nat.ltb_spec j n); [reflexivity|lia].
    - subst j. rewrite Nat.eqb_refl. rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn. replace (n - Nat.min n (length img))%nat with 0%nat by lia. reflexivity.
    - rewrite (proj2 (Nat.eqb_neq j n) ltac:(lia)). rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn.
      replace (j - Nat.min n (length img))%nat with (S (j - n - 1))%nat by lia. cbn [app nth_error]. rewrite nth_error_skipn. f_equal. lia.
  Qed.

  Lemma store_cell (img : list nat) (m : mem) (n v : nat) :
    imageAt (map wn img) m -> (n < length img)%nat ->
    exists m', Memory.store access_size.word m (Zmod.add dataBase (bits.of_Z 32 (Z.of_nat n * SeparationLogic.bytes_per_word (width := 32)))) (wn v) = Some m' /\
      imageAt (map wn (setNth n v img)) m'.
  Proof.
    intros H Hn.
    destruct (store_to_word_array dataBase (map wn img) (emp True) m (Z.of_nat n) (wn v) (with_emp_True _ m H)) as (nw & m' & Hs & Hsep & Hnth & Hoth & Hlen); [rewrite length_map; lia|].
    exists m'. split; [exact Hs|]. assert (E : nw = map wn (setNth n v img)).
    { apply nth_error_ext. intros j. rewrite Nat2Z.id in Hnth, Hoth. rewrite nth_error_map, nth_error_setNth by exact Hn.
      destruct (Nat.eqb_spec j n) as [->|ne]; [rewrite Hnth; reflexivity|].
      destruct (nth_error img j) as [w|] eqn:Ej.
      - cbn [option_map]. apply Hoth; [exact ne|]. rewrite nth_error_map, Ej. reflexivity.
      - cbn [option_map]. apply nth_error_None. rewrite Hlen, length_map. apply nth_error_None in Ej. exact Ej. }
    rewrite <- E. exact (drop_emp_True _ m' Hsep).
  Qed.

  (* the locals a command reads or writes *)
  Fixpoint lC (c : Cm) : list nat :=
    match c with
    | CSkip => nil | CSet i e => i :: lE e | CSt a e => lE a ++ lE e
    | CSeq c1 c2 => lC c1 ++ lC c2 | CIf e c1 c2 => lE e ++ lC c1 ++ lC c2
    end.

  (* the simulation of a command: its code runs, and leaves the memory as the image of the run and the locals as the locals of the run (temporaries aside) *)
  Definition TCexec (c : Cm) : Prop :=
    forall k k0 t m0 l0 mc0 (img : list nat) (lc : Loc) (U : list nat) post,
      imageAt (map wn img) m0 -> (forall i, In i U -> map.get l0 (lv i) = Some (wn (lc i))) -> incl (lC c) U ->
      fitC (Wof 32) c (img, lc) ->
      (forall k' t' m' l' mc', t' = t -> imageAt (map wn (fst (exC c (img, lc)))) m' ->
         (forall i, In i U -> map.get l' (lv i) = Some (wn (snd (exC c (img, lc)) i))) -> post k' t' m' l' mc') ->
      exec funs (tCc c k) k0 t m0 l0 mc0 post.

  Lemma tC_exec c : TCexec c.
  Proof.
    induction c as [i e|a e|c1 IH1 c2 IH2|e c1 IH1 c2 IH2|].
    - (* CSet *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc [Hv [Hld Hst]] Hpost. cbn [tCc]. cbn [valC ldC stC lC fst snd] in *.
      apply exec_seq_cps. eapply tX_exec; [exact Himg|exact HL|intros z Hz; apply Hinc; right; exact Hz|exact Hv|exact Hld|].
      intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Ev1. subst t1 m1.
      destruct (Ev1 k1 mc1) as (kk & mcc & E). eapply exec.set; [exact E|].
      apply Hpost; [reflexivity|exact Himg|]. cbn [exC fst snd]. intros i' Hi'. unfold upd.
      rewrite map.get_put_dec. destruct (String.eqb_spec (lv i) (lv i')) as [e1|ne].
      + apply lv_inj in e1. subst i'. rewrite Nat.eqb_refl. reflexivity.
      + destruct (Nat.eqb_spec i i') as [->|ne']; [exfalso; apply ne; reflexivity|]. rewrite (Lag_lv _ _ _ _ _ Lag1). apply HL. exact Hi'.
    - (* CSt *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc [Hv [[Hla Hle] Hst]] Hpost. cbn [tCc]. cbn [valC ldC stC lC fst snd] in *. destruct Hv as [Hva Hve].
      apply exec_seq_cps. apply exec_seq_cps.
      eapply tX_exec; [exact Himg|exact HL|intros z Hz; apply Hinc; apply in_or_app; left; exact Hz|exact Hva|exact Hla|].
      intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Eva. subst t1 m1.
      eapply tX_exec; [exact Himg|intros i Hi; rewrite (Lag_lv _ _ _ _ _ Lag1); apply HL; exact Hi|intros z Hz; apply Hinc; apply in_or_app; right; exact Hz|exact Hve|exact Hle|].
      intros k2 t2 m2 l2 mc2 Ht Hm Lag2 Eve. subst t2 m2.
      assert (Eva2 : Ev m0 l2 (tXx a k) (wn (exE img lc a))) by (eapply Ev_ext; [exact (Lag_stable _ _ _ _ _ _ Lag2 (tXx_vars a k))|exact Eva]).
      destruct (store_cell img m0 (exE img lc a) (exE img lc e) Himg Hst) as (m' & Hstore & Himg').
      assert (Eaddr : Ev m0 l2 (addrE (tXx a k)) (Zmod.add dataBase (bits.of_Z 32 (Z.of_nat (exE img lc a) * SeparationLogic.bytes_per_word (width := 32))))).
      { rewrite <- addr_val. unfold addrE. apply Ev_op; [apply Ev_lit|]. apply Ev_op; [apply Ev_lit|exact Eva2]. }
      destruct (Eaddr k2 mc2) as (ka' & mca' & Ea').
      destruct (Eve ka' mca') as (kv & mcv & Ev').
      eapply exec.store; [exact Ea'|exact Ev'|exact Hstore|].
      apply Hpost; [reflexivity| |].
      + cbn [exC fst snd]. exact Himg'.
      + cbn [exC fst snd]. intros i' Hi'. rewrite (Lag_lv _ _ _ _ _ Lag2), (Lag_lv _ _ _ _ _ Lag1). apply HL. exact Hi'.
    - (* CSeq *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc [Hv [Hld Hst]] Hpost. cbn [tCc]. cbn [valC ldC stC lC fst snd] in *. destruct Hv as [Hv1 Hv2]. destruct Hld as [Hl1 Hl2]. destruct Hst as [Hs1 Hs2].
      apply exec_seq_cps. eapply IH1; [exact Himg|exact HL|intros z Hz; apply Hinc; apply in_or_app; left; exact Hz|exact (conj Hv1 (conj Hl1 Hs1))|].
      intros k1 t1 m1 l1 mc1 Ht Himg1 HL1. subst t1.
      pose proof (surjective_pairing (exC c1 (img, lc))) as Sp. rewrite Sp in Hv2, Hl2, Hs2.
      eapply IH2; [exact Himg1|exact HL1|intros z Hz; apply Hinc; apply in_or_app; right; exact Hz|exact (conj Hv2 (conj Hl2 Hs2))|].
      intros k2 t2 m2 l2 mc2 Ht Himg2 HL2. subst t2. rewrite <- Sp in Himg2, HL2. apply Hpost; [reflexivity|exact Himg2|exact HL2].
    - (* CIf *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc [Hv [Hld Hst]] Hpost. cbn [tCc]. cbn [valC ldC stC lC fst snd] in *. destruct Hv as [Hve Hvb]. destruct Hld as [Hle Hlb].
      apply exec_seq_cps. eapply tX_exec; [exact Himg|exact HL|intros z Hz; apply Hinc; apply in_or_app; left; exact Hz|exact Hve|exact Hle|].
      intros k1 t1 m1 l1 mc1 Ht Hm Lag1 Ev1. subst t1 m1.
      destruct (Ev1 k1 mc1) as (kk & mcc & E).
      pose proof (valE_small _ _ _ _ eq_refl Hve) as Hs.
      assert (HL1 : forall i, In i U -> map.get l1 (lv i) = Some (wn (lc i))) by (intros i Hi; rewrite (Lag_lv _ _ _ _ _ Lag1); apply HL; exact Hi).
      destruct (Nat.eqb_spec (exE img lc e) 0) as [Z0|NZ].
      + eapply exec.if_false; [exact E|rewrite Z0; vm_compute; reflexivity|].
        eapply IH2; [exact Himg|exact HL1|intros z Hz; apply Hinc; rewrite !in_app_iff; tauto|exact (conj Hvb (conj Hlb Hst))|].
        intros k2 t2 m2 l2 mc2 Ht Himg2 HL2. subst t2. apply Hpost; [reflexivity| |].
        * cbn [exC fst snd]. rewrite Z0. cbn [Nat.eqb]. exact Himg2.
        * intros i Hi. cbn [exC fst snd]. rewrite Z0. cbn [Nat.eqb]. exact (HL2 i Hi).
      + eapply exec.if_true; [exact E|rewrite uns_wn by exact Hs; lia|].
        assert (Hb : Nat.eqb (exE img lc e) 0 = false) by (apply Nat.eqb_neq; exact NZ).
        eapply IH1; [exact Himg|exact HL1|intros z Hz; apply Hinc; rewrite !in_app_iff; tauto|exact (conj Hvb (conj Hlb Hst))|].
        intros k2 t2 m2 l2 mc2 Ht Himg2 HL2. subst t2. apply Hpost; [reflexivity| |].
        * cbn [exC fst snd]. rewrite Hb. exact Himg2.
        * intros i Hi. cbn [exC fst snd]. rewrite Hb. exact (HL2 i Hi).
    - (* CSkip *)
      intros k k0 t m0 l0 mc0 img lc U post Himg HL Hinc _ Hpost. cbn [tCc]. apply exec.skip. apply Hpost; [reflexivity|exact Himg|exact HL].
  Qed.
End Sim.
