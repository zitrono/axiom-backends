(* Alpha.BackendRiscv.FrontRefine (item wordir-to-bedrock2; architect:riscv-end-to-end (7), architect:refine-fits, architect:refine-decodes-only): the function of a WordIR entry and the Refine from the core of a WordIR program to the adapter's bedrock2 source core of the compiled program.
   THE FUNCTIONS. One function per entry of the program: its parameters are the locals that the arguments set (inAt j, for the arity of the entry), its results the first locals of the answer (outAt j, for the bound R of the answer's cells), its body sets every other local it names to zero and then runs the compiled command.
   THE STATE RELATION is written here: the memory holds the image (Boot.imageAt of the words of the cells), and the image satisfies the fit's invariant (WordFit.Inv, at the length, the bound M of the cells and nothing of the locals). The trace, the leakage and the metrics of the bedrock2 state are free.
   THE REQUESTS (rFits): an entry of the program, as many values as the entry takes (at most 8), each below 2^32. *)
From Stdlib Require Import List ZArith String Lia Arith.
Import ListNotations.
From coqutil Require Import Map.Interface Map.Properties Word.Bitwidth Word.Bitwidth32 Byte.
From bedrock2 Require Import Syntax Semantics MetricLeakageSemantics MetricLogging.
From Alpha.Arch Require Import Backend_units.Backend__Core AppToMachine_units.AppToMachine__Refine.
From Alpha.Arch Require Import WordIR_units.WordIR__WordIR WordIR_units.WordIR__Access WordIR_units.WordIR__ProgramCore.
From Alpha.ArchKit Require Import WordIR_units.WordIR__WordFit.
From compiler Require Import SeparationLogic.
From Alpha.BackendRiscv Require Import MemMap Boot Front Fit.
Local Open Scope string_scope.

(* the locals that the arguments set: the others are 0 *)
Lemma argAt_none (inAt : nat -> nat) (vs : list nat) : forall j l : nat, (forall k, (k < List.length vs)%nat -> inAt (j + k)%nat <> l) -> argAt inAt j vs l = 0%nat.
Proof.
  induction vs as [|v r IH]; intros j l H; cbn [argAt]; [reflexivity|].
  destruct (Nat.eqb_spec (inAt j) l) as [e|ne]; [exfalso; apply (H 0%nat); [cbn; lia|]; rewrite Nat.add_0_r; exact e|].
  apply IH. intros k Hk. replace (S j + k)%nat with (j + S k)%nat by lia. apply H. cbn [List.length]. lia.
Qed.

Section Zip.
  Context {V : Type} {M : map.map string V} {Mok : map.ok M}.
  Lemma zip_other (ks : list string) : forall (vs : list V) (m m' : M), map.putmany_of_list_zip ks vs m = Some m' -> forall y, ~ In y ks -> map.get m' y = map.get m y.
  Proof.
    induction ks as [|k ks IH]; intros [|v vs] m m' H y Hy; cbn [map.putmany_of_list_zip] in H; try discriminate.
    - injection H as <-. reflexivity.
    - rewrite (IH _ _ _ H y (fun h => Hy (or_intror h))). rewrite map.get_put_dec. destruct (String.eqb_spec k y) as [->|ne]; [exfalso; apply Hy; left; reflexivity|reflexivity].
  Qed.
  Lemma zip_get (ks : list string) : NoDup ks -> forall (vs : list V) (m m' : M), map.putmany_of_list_zip ks vs m = Some m' ->
    forall j v, nth_error vs j = Some v -> (j < List.length ks)%nat -> map.get m' (nth j ks EmptyString) = Some v.
  Proof.
    induction ks as [|k ks IH]; intros Hnd [|w vs] m m' H j v Hj Hl; cbn [map.putmany_of_list_zip] in H; try discriminate; cbn [List.length] in Hl; [lia|].
    inversion Hnd as [|? ? Hk Hnd']; subst. destruct j as [|j].
    - cbn [nth nth_error] in *. injection Hj as <-. rewrite (zip_other _ _ _ _ H k Hk). apply map.get_put_same.
    - cbn [nth nth_error] in *. exact (IH Hnd' _ _ _ H j v Hj ltac:(lia)).
  Qed.
End Zip.

Lemma zip_exists {V : Type} {M : map.map string V} (ks : list string) : forall (vs : list V) (m : M), List.length ks = List.length vs -> exists m', map.putmany_of_list_zip ks vs m = Some m'.
Proof.
  induction ks as [|k ks IH]; intros [|v vs] m H; cbn [List.length] in H; try discriminate.
  - exists m. reflexivity.
  - cbn [map.putmany_of_list_zip]. apply IH. lia.
Qed.


Lemma argAt_pred (inAt : nat -> nat) (P : nat -> Prop) (vs : list nat) : P 0%nat -> (forall v, In v vs -> P v) -> forall j l, P (argAt inAt j vs l).
Proof.
  intros H0 H. induction vs as [|v r IH] in H |- *; intros j l; cbn [argAt]; [exact H0|].
  destruct (Nat.eqb (inAt j) l); [apply H; left; reflexivity|]. apply IH. intros w Hw. apply H. right. exact Hw.
Qed.

Lemma firstn_seq' n : forall m s, firstn n (seq s m) = seq s (Nat.min n m).
Proof.
  induction n as [|n IH]; intros [|m] s; cbn [seq firstn Nat.min]; try reflexivity. f_equal. apply IH.
Qed.

(* the prologue: every local it names is zero, every other variable is as it was *)
Fixpoint prologue (ns : list nat) : cmd :=
  match ns with nil => cmd.skip | i :: r => cmd.seq (cmd.set (lv i) (lit 0)) (prologue r) end.

Section Front.
  Local Notation word := (bits 32).
  Context {mem : map.map word byte} {mem_ok : map.ok mem}
          {skm : forall T : Type, map.map string T} {skm_ok : forall T, map.ok (skm T)}
          {ext_spec : LeakageSemantics.ExtSpec}.

  Lemma prologue_exec (funs : Semantics.env) {pick_sp : LeakageSemantics.PickSp} (ns : list nat) :
    forall k t (m : mem) (l : skm word) mc (post : _ -> _ -> _ -> _ -> _ -> Prop),
      (forall k' mc' l', (forall i, In i ns -> map.get l' (lv i) = Some (wn 0)) -> (forall y, (forall i, In i ns -> y <> lv i) -> map.get l' y = map.get l y) -> post k' t m l' mc') ->
      exec funs (prologue ns) k t m l mc post.
  Proof.
    induction ns as [|i r IH]; intros k t m l mc post H; cbn [prologue].
    - apply exec.skip. apply H; [intros i []|intros y _; reflexivity].
    - apply exec_seq_cps. destruct (Ev_lit m l 0 k mc) as (k' & mc' & E).
      eapply exec.set; [exact E|]. apply IH. intros k'' mc'' l'' Hz Ho. apply H.
      + intros i' Hi'. destruct (Nat.eq_dec i' i) as [->|ne].
        * destruct (in_dec Nat.eq_dec i r) as [Hin|Hnin]; [exact (Hz i Hin)|].
          rewrite (Ho (lv i)); [apply map.get_put_same|]. intros i'' Hi'' E2. apply lv_inj in E2. subst. exact (Hnin Hi'').
        * destruct Hi' as [<-|Hi']; [exfalso; apply ne; reflexivity|exact (Hz i' Hi')].
      + intros y Hy. rewrite (Ho y); [|intros i'' Hi''; apply Hy; right; exact Hi'']. rewrite map.get_put_dec. destruct (String.eqb_spec (lv i) y) as [e|ne]; [exfalso; apply (Hy i (or_introl eq_refl)); symmetry; exact e|reflexivity].
  Qed.
End Front.

(* the existence of the memory of an image *)
Section Exists.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Lemma imageAt_exists (cells : list (bits 32)) : (4 * Z.of_nat (List.length cells) <= dataMax)%Z -> exists m : mem, imageAt cells m.
  Proof.
    intros H. set (bs := List.flat_map (fun x => LittleEndianList.le_split (Z.to_nat SeparationLogic.bytes_per_word) (Zmod.unsigned x)) cells).
    assert (Hl : List.length bs = (4 * List.length cells)%nat) by exact (image_bytes_length cells).
    exists (map.of_list_word_at dataBase bs). unfold imageAt.
    refine (proj2 (cast_word_array_to_bytes cells dataBase (map.of_list_word_at dataBase bs)) _).
    apply array_of_map. rewrite Hl. unfold dataMax in H. rewrite p32. lia.
  Qed.
End Exists.

Section FrontRefine.
  Local Notation word := (bits 32).
  Context {mem : map.map word byte} {mem_ok : map.ok mem}
          {skm : forall T : Type, map.map string T} {skm_ok : forall T, map.ok (skm T)}
          {ext_spec : LeakageSemantics.ExtSpec}.
  Context {E : Type} (code : E -> Cm) (init : list nat -> Prop) (inAt outAt answerLen : nat -> nat)
          (nm : E -> string) (ar : E -> nat) (es : list E) (R : nat) (x0 : list nat) (Len M : N).

  (* the program: a name for each entry, the arity of an entry within the eight argument registers, the answer within the eight result registers *)
  Hypothesis Hin : forall a b, inAt a = inAt b -> a = b.
  Hypothesis Hout : forall a b, outAt a = outAt b -> a = b.
  Hypothesis Hnm : NoDup (List.map nm es).
  Hypothesis Har : forall e, In e es -> (ar e <= 8)%nat.
  Hypothesis HR : (1 <= R)%nat /\ (R <= 8)%nat.
  Hypothesis Hans : forall t, (answerLen t <= R)%nat.
  (* the start: the one initial image, within the bounds of the fit *)
  Hypothesis Hinit : forall x, init x <-> x = x0.
  Hypothesis Hlen0 : (4 * Z.of_nat (List.length x0) <= dataMax)%Z.
  (* the fit: every entry of the program fits the width 32, from an image of the length Len and cells at most M, with arguments below 2^32 *)
  Hypothesis Hfit : forall e, In e es -> fitProg 32 Len M 4294967295%N (code e) = true.

  Definition ImgInv (x : list nat) : Prop := Inv Len M 0%N (x, fun _ => 0%nat).
  Hypothesis Hx0 : ImgInv x0.

  Definition parIdx (e : E) : list nat := map inAt (seq 0 (ar e)).
  Definition params (e : E) : list string := map (fun j => lv (inAt j)) (seq 0 (ar e)).
  Definition retsV : list string := map (fun j => lv (outAt j)) (seq 0 R).
  Definition unitsOf (e : E) : list nat := nodup Nat.eq_dec (lC (code e) ++ map outAt (seq 0 R) ++ parIdx e).
  Definition zeroed (e : E) : list nat := filter (fun i => negb (existsb (Nat.eqb i) (parIdx e))) (unitsOf e).
  Definition fnBody (e : E) : cmd := cmd.seq (prologue (zeroed e)) (tCc (code e) 0).
  Definition fnOf (e : E) : string * (list string * list string * cmd) := (nm e, (params e, retsV, fnBody e)).
  Definition functions : list (string * (list string * list string * cmd)) := map fnOf es.
  Definition img0 : list word := map wn x0.

  (* the reply of the machine read back: the words as numbers, the tag at the first, then as many as the tag says *)
  Definition decode (r' : list word) : list nat :=
    let r := map (fun w => Z.to_nat (Zmod.unsigned w)) r' in firstn (answerLen (nth 0%nat r 0%nat)) r.

  Local Notation CoreC := (programCore code init inAt outAt answerLen).
  Local Notation CoreS := (@Fit.srcCore mem skm ext_spec functions img0).

  Definition rStF (x : list nat) (s : Fit.SState) : Prop := imageAt (map wn x) (Fit.sm s) /\ ImgInv x.
  Definition rFitsF (q : E * list nat) : Prop := In (fst q) es /\ List.length (snd q) = ar (fst q) /\ forall v, In v (snd q) -> small v.

  Lemma initFwd : forall x, cInit CoreC x -> exists s, cInit CoreS s /\ rStF x s.
  Proof.
    intros x Hx. cbn [cInit programCore] in Hx. apply Hinit in Hx. subst x.
    destruct (imageAt_exists img0) as (m0 & Hm0); [unfold img0; rewrite length_map; exact Hlen0|].
    exists (Fit.mkSS nil nil m0 bedrock2.MetricLogging.EmptyMetricLog nil). split.
    - cbn [cInit Fit.srcCore]. unfold Fit.srcInit. cbn. repeat split. exact Hm0.
    - split; [exact Hm0|exact Hx0].
  Qed.

  Lemma initBwd : forall s, cInit CoreS s -> exists x, cInit CoreC x /\ rStF x s.
  Proof.
    intros s Hs. cbn [cInit Fit.srcCore] in Hs. unfold Fit.srcInit in Hs. destruct Hs as (_ & _ & _ & _ & Hm).
    exists x0. split; [cbn [cInit programCore]; apply Hinit; reflexivity|]. split; [exact Hm|exact Hx0].
  Qed.
  Lemma NoDup_map_inj {A B : Type} (f : A -> B) (l : list A) : (forall a b, f a = f b -> a = b) -> NoDup l -> NoDup (map f l).
  Proof.
    intros Hf H. induction H as [|x l Hx Hl IH]; cbn [map]; [constructor|].
    constructor; [|exact IH]. intros Hi2. apply in_map_iff in Hi2. destruct Hi2 as (y & Hy & Hi2). apply Hf in Hy. subst. exact (Hx Hi2).
  Qed.

  Lemma get_funs e : In e es -> map.get (map.of_list (map := Semantics.env) functions) (nm e) = Some (params e, retsV, fnBody e).
  Proof.
    intros He. apply map.get_of_list_In_NoDup.
    - unfold functions. rewrite map_map. exact Hnm.
    - unfold functions. apply in_map_iff. exists e. split; [reflexivity|exact He].
  Qed.

  Lemma params_nodup e : NoDup (params e).
  Proof. unfold params. apply NoDup_map_inj; [intros a b H; apply lv_inj in H; exact (Hin _ _ H)|apply seq_NoDup]. Qed.

  Lemma getmany_rets (l' : skm word) (g : nat -> nat) : (forall j, (j < R)%nat -> map.get l' (lv (outAt j)) = Some (wn (g j))) ->
    map.getmany_of_list l' retsV = Some (map (fun j => wn (g j)) (seq 0 R)).
  Proof.
    intros H. unfold map.getmany_of_list, retsV. rewrite map_map.
    assert (G : forall js, (forall j, In j js -> (j < R)%nat) -> List.option_all (map (fun j => map.get l' (lv (outAt j))) js) = Some (map (fun j => wn (g j)) js)).
    { induction js as [|j js IH]; intros Hj; cbn [map List.option_all]; [reflexivity|]. rewrite (H j (Hj j (or_introl eq_refl))). rewrite (IH (fun j' Hj' => Hj j' (or_intror Hj'))). reflexivity. }
    apply G. intros j Hj. apply in_seq in Hj. lia.
  Qed.
  Lemma decode_rets (g : nat -> nat) : (forall j, (j < R)%nat -> small (g j)) ->
    decode (map (fun j => wn (g j)) (seq 0 R)) = map g (seq 0 (answerLen (g 0%nat))).
  Proof.
    intros Hs. unfold decode.
    assert (Hr : map (fun w => Z.to_nat (Zmod.unsigned w)) (map (fun j => wn (g j)) (seq 0 R)) = map g (seq 0 R)).
    { rewrite map_map. apply map_ext_in. intros j Hj. apply in_seq in Hj. rewrite uns_wn by (apply Hs; lia). apply Nat2Z.id. }
    rewrite Hr.
    assert (H0 : nth 0%nat (map g (seq 0 R)) 0%nat = g 0%nat) by (destruct HR as [HR1 _]; destruct R as [|R']; [lia|reflexivity]).
    rewrite H0, firstn_map, firstn_seq'. f_equal. f_equal. pose proof (Hans (g 0%nat)). lia.
  Qed.
  (* the locals after the prologue are those the arguments set *)
  Lemma entry_locals e (args : list nat) (l l1 : skm word) :
    List.length args = ar e ->
    map.putmany_of_list_zip (params e) (map wn args) map.empty = Some l ->
    (forall i, In i (zeroed e) -> map.get l1 (lv i) = Some (wn 0)) ->
    (forall y, (forall i, In i (zeroed e) -> y <> lv i) -> map.get l1 y = map.get l y) ->
    forall i, In i (unitsOf e) -> map.get l1 (lv i) = Some (wn (argLocals inAt args i)).
  Proof.
    intros Hlen Hz Hz1 Ho1 i Hi.
    destruct (in_dec Nat.eq_dec i (parIdx e)) as [Hp|Hnp].
    - unfold parIdx in Hp. apply in_map_iff in Hp. destruct Hp as (j & <- & Hj). apply in_seq in Hj.
      rewrite Ho1.
      + rewrite (argLocals_nth inAt Hin args j) by lia.
        assert (Hn : nth j (params e) EmptyString = lv (inAt j)).
        { apply nth_error_nth. unfold params. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (ar e)); [reflexivity|lia]. }
        pose proof (zip_get (params e) (params_nodup e) (map wn args) map.empty l Hz j (wn (nth j args 0%nat))) as G.
        rewrite Hn in G. apply G; [rewrite nth_error_map; rewrite (nth_error_nth' args 0%nat) by lia; reflexivity|unfold params; rewrite length_map, length_seq; lia].
      + intros i' Hi' Ee. apply lv_inj in Ee. unfold zeroed in Hi'. apply filter_In in Hi'. destruct Hi' as [_ Hi']. apply Bool.negb_true_iff in Hi'.
        assert (Hex : existsb (Nat.eqb i') (parIdx e) = true) by (apply existsb_exists; exists i'; split; [rewrite <- Ee; unfold parIdx; apply in_map_iff; exists j; split; [reflexivity|apply in_seq; lia]|apply Nat.eqb_refl]).
        rewrite Hex in Hi'. discriminate.
    - assert (Hzr : In i (zeroed e)).
      { unfold zeroed. apply filter_In. split; [exact Hi|]. apply Bool.negb_true_iff. destruct (existsb (Nat.eqb i) (parIdx e)) eqn:Ex; [exfalso; apply Hnp; apply existsb_exists in Ex; destruct Ex as (y & Hy & Hy2); apply Nat.eqb_eq in Hy2; subst; exact Hy|reflexivity]. }
      rewrite (Hz1 i Hzr). f_equal. f_equal. unfold argLocals. symmetry. apply argAt_none. intros k Hk Ee. apply Hnp. rewrite Hlen in Hk. unfold parIdx. apply in_map_iff. exists k. split; [rewrite Nat.add_0_l in Ee; exact Ee|apply in_seq; lia].
  Qed.
  Lemma fwd_step (x : list nat) (s : Fit.SState) (e : E) (args : list nat) (Post : list nat -> list nat -> Prop) :
    rStF x s -> rFitsF (e, args) -> cStep CoreC x (e, args) Post ->
    cStep CoreS s (nm e, map wn args) (fun s' r' => exists x', Post x' (decode r') /\ rStF x' s').
  Proof.
    intros [Himg Hinv] [He [Hlen Hsm]] Hc. cbn [fst snd] in *.
    cbn [cStep programCore] in Hc. destruct Hc as [Hacc Hpost]. cbn [cStep Fit.srcCore]. unfold Fit.srcSafe. cbn [fst snd].
    split; [rewrite length_map, Hlen; exact (Har e He)|].
    destruct (zip_exists (params e) (map wn args) (map.empty : skm word)) as (l & Hz); [unfold params; rewrite !length_map, length_seq, Hlen; reflexivity|].
    exists (params e), retsV, (fnBody e), l. split; [exact (get_funs e He)|]. split; [exact Hz|].
    intros pick_sp. unfold fnBody. apply exec_seq_cps.
    set (lc := argLocals inAt args) in *.
    (* the fit *)
    destruct Hinv as (HL0 & HM0 & _).
    assert (Hlc : forall i, N.le (N.of_nat (lc i)) 4294967295%N).
    { intros i. assert (Hs : small (lc i)) by (apply (argAt_pred inAt small); [exact small0|exact Hsm]). unfold small in Hs. lia. }
    pose proof (Hfit e He) as Hft. unfold fitProg in Hft. apply Bool.andb_true_iff in Hft. destruct Hft as [Hok Hle]. 
    assert (Hfit' : fitC (Wof 32) (code e) (x, lc) /\ Inv Len M (abL (absC (Wof 32) Len (code e) M 4294967295%N)) (exC (code e) (x, lc))).
    { apply (fitProg_sound 32 (code e) Len M 4294967295%N (x, lc)); [exact (conj HL0 (conj HM0 Hlc))|]. unfold fitProg. rewrite Hok, Hle. reflexivity. }
    destruct Hfit' as [Hfc Hinv'].
    assert (HLlt : N.lt (abL (absC (Wof 32) Len (code e) M 4294967295%N)) (Wof 32)) by (apply absC_L_lt; [exact Hok|rewrite Wof32; lia]).
    eapply prologue_exec. intros k1 mc1 l1 Hz1 Ho1.
    eapply (tC_exec (map.of_list (map := Semantics.env) functions) (code e) 0%nat _ _ _ _ _ x lc (unitsOf e)); [exact Himg|exact (entry_locals e args l l1 Hlen Hz Hz1 Ho1)|
      intros i Hi; unfold unitsOf; apply nodup_In; rewrite !in_app_iff; left; exact Hi|exact Hfc|].
    intros k' t' m' l' mc' Ht Himg' HL'. subst t'.
    set (g := fun j => snd (exC (code e) (x, lc)) (outAt j)).
    assert (Hgs : forall j, (j < R)%nat -> small (g j)).
    { intros j Hj. pose proof ((proj2 (proj2 Hinv')) (outAt j)) as H1. pose proof Wof32 as W32.
      unfold small, g. lia. }
    exists (map (fun j => wn (g j)) (seq 0 R)). split.
    - apply getmany_rets. intros j Hj. apply HL'. unfold unitsOf. apply nodup_In. rewrite !in_app_iff. right. left. apply in_map_iff. exists j. split; [reflexivity|apply in_seq; lia].
    - exists (fst (exC (code e) (x, lc))). split.
      + rewrite (decode_rets g Hgs). exact Hpost.
      + split; [exact Himg'|]. destruct Hinv' as (Hl' & Hm' & _). exact (conj Hl' (conj Hm' (fun i => N.le_refl _))).
  Qed.
  (* THE REFINE: the core of the WordIR program is refined by the adapter's bedrock2 source core of the compiled program. A request is carried by the name of its entry and its values as words; the reply is read back from the words; the state relation is the image in the memory with the invariant of the fit; the requests it speaks of are those that fit. *)
  Definition frontRefine : Refine CoreC CoreS.
  Proof.
    refine (mkRefine CoreC CoreS (fun q => (nm (fst q), map wn (snd q))) (fun q r' => decode r') rFitsF rStF initFwd initBwd _).
    intros x s q Post Hs Hf Hc. destruct q as [e args]. exact (fwd_step x s e args Post Hs Hf Hc).
  Defined.
End FrontRefine.
