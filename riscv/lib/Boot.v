(* Alpha.BackendRiscv.Boot (item adapter-start-states; architect:adapter-boot-exists (1), (2), (3), (6)): the layout of the image in the adapter's memory (one predicate) and the existence of a boot memory.
   imageAt cells: the image, an array of words in order from the data base of the memory map (MemMap), the base word cell by cell, four bytes a cell. This is the one layout predicate; the front's state relation and the Backend read it.
   bootMem_exists: for a program whose instructions are all valid encodings (bvalidInstructions, decided per program), an image and sizes that fit the map (sizesFit), the memory of a boot exists: the code at the code base, the stack below the top of the RAM, the image where imageAt puts it, no other cell, and every cell inside the map. The lemmas on the encoding of the code (instrencode, program_of_bytes, bytes_range) are those of the closure's CompilerInvariant (compiler.CompilerInvariant, not compiled in the image), restated here. *)
From Stdlib Require Import ZArith List Lia.
From coqutil Require Import Map.Interface Map.Properties Map.OfListWord Word.Bitwidth Word.Bitwidth32 Word.Properties Byte.
From coqutil.Tactics Require Import Simp.
From coqutil.Map Require Import Separation SeparationLogic.
From riscv.Spec Require Import Decode.
From riscv.Utility Require Import Utility Encode bverify.
From bedrock2 Require Import Array.
From compiler Require Import SeparationLogic LowerPipeline DivisibleBy4 RunInstruction.
From Alpha.BackendRiscv Require Import MemMap.
Import ListNotations.
Local Open Scope Z_scope.

Section Boot.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Local Notation word := (bits 32).
  Context (iset : InstructionSet).
  Local Notation program := (program (mem := mem) iset).
  Local Notation ptsto_bytes := (ptsto_bytes (mem := mem)).

  Definition instrencode (p : list Instruction) : list byte := List.flat_map (fun inst => LittleEndianList.le_split 4 (encode inst)) p.

  Lemma program_of_bytes (instrs : list Instruction) (p_code : word) :
    Zmod.unsigned p_code mod 4 = 0 ->
    Forall (fun i => verify i iset \/ valid_InvalidInstruction i) instrs ->
    iff1 (ptsto_bytes p_code (instrencode instrs)) (program p_code instrs).
  Proof.
    revert p_code. induction instrs; intros p_code A V.
    - reflexivity.
    - simp. unfold program in *. rewrite array_cons.
      rewrite <- IHinstrs; [|DivisibleBy4.solve_divisibleBy4|assumption].
      cbn [instrencode flat_map]; fold (instrencode instrs).
      cbv [ptsto_bytes]. rewrite array_append'. Morphisms.f_equiv.
      + cbv [ptsto_instr truncated_scalar].
        etransitivity. { eapply array1_iff_eq_of_list_word_at; trivial.
          rewrite LittleEndianList.length_le_split. lia. }
        rewrite !sep_assoc, !sep_emp_emp, <-sep_emp_True_r; Morphisms.f_equiv; [cancel|].
        apply RunInstruction.iff1_emp; simpl Memory.bytes_per; intuition auto.
        all : lia.
  Qed.

  Definition codeBase : word := bits.of_Z 32 codeLo.
  Definition dataBase : word := bits.of_Z 32 dataLo.
  Definition ramTopW : word := bits.of_Z 32 ramTop.
  Definition retAddr : word := bits.of_Z 32 retAt.
  (* the layout of the image: one predicate, the words in order from the data base *)
  Definition imageAt (cells : list word) : mem -> Prop := word_array (mem := mem) dataBase cells.

  Lemma with_emp_True (P : mem -> Prop) (m : mem) : P m -> sep P (emp True) m.
  Proof. intros H. exact (proj2 (sep_emp_True_r P m) H). Qed.

  Lemma drop_emp_True (P : mem -> Prop) (m : mem) : sep P (emp True) m -> P m.
  Proof. intros H. exact (proj1 (sep_emp_True_r P m) H). Qed.

  (* the cells of a memory lie in a set of addresses *)
  Definition dom (R : Z -> Prop) (m : mem) : Prop := forall k v, map.get m k = Some v -> R (Zmod.unsigned k).

  Lemma dom_disjoint Ra Rb ma mb : dom Ra ma -> dom Rb mb -> (forall z, Ra z -> Rb z -> False) -> map.disjoint ma mb.
  Proof. intros A B C k v1 v2 H1 H2. exact (C _ (A _ _ H1) (B _ _ H2)). Qed.

  Lemma dom_putmany Ra Rb ma mb : dom Ra ma -> dom Rb mb -> dom (fun z => Ra z \/ Rb z) (map.putmany ma mb).
  Proof.
    intros A B k v H. rewrite map.get_putmany_dec in H. destruct (map.get mb k) eqn:E.
    - injection H as <-. right. exact (B _ _ E).
    - left. exact (A _ _ H).
  Qed.

  Lemma dom_mono (R R' : Z -> Prop) m : dom R m -> (forall z, R z -> R' z) -> dom R' m.
  Proof. intros A B k v H. exact (B _ (A _ _ H)). Qed.

  (* a byte array holds its own addresses and no others *)
  Lemma bytes_dom (bs : list byte) (a : word) (m : mem) :
    array ptsto (bits.of_Z 32 1) a bs m -> Zmod.unsigned a + Z.of_nat (length bs) < 2 ^ 32 ->
    dom (fun z => Zmod.unsigned a <= z < Zmod.unsigned a + Z.of_nat (length bs)) m.
  Proof.
    intros H L k v Hk. pose proof (bits.unsigned_range a ltac:(lia)) as Ra. pose proof (bits.unsigned_range k ltac:(lia)) as Rk.
    assert (Hl : (Z.of_nat (length bs) <= 2 ^ 32)%Z) by lia.
    apply (proj1 (array1_iff_eq_of_list_word_at a bs Hl m)) in H.
    assert (E : map.of_list_word_at a bs = m) by exact H. subst m.
    assert (Hn : map.get (map.of_list_word_at a bs) k <> None) by (rewrite Hk; discriminate).
    apply (proj1 (map.get_of_list_word_at_domain (width := 32) (ltac:(lia)) a bs k)) in Hn. rewrite bits.unsigned_sub in Hn.
    destruct (Z.le_gt_cases (Zmod.unsigned a) (Zmod.unsigned k)) as [C|C].
    - rewrite Z.mod_small in Hn by lia. lia.
    - rewrite <- (Z.mod_add _ 1 (2 ^ 32)) in Hn by lia. rewrite Z.mod_small in Hn by lia. lia.
  Qed.

  Lemma instrencode_length (instrs : list Instruction) : length (instrencode instrs) = (4 * length instrs)%nat.
  Proof. induction instrs; [reflexivity|]. cbn [instrencode flat_map]. fold (instrencode instrs). rewrite length_app, LittleEndianList.length_le_split, IHinstrs. cbn [length]. lia. Qed.

  Lemma image_bytes_length (cells : list word) :
    length (List.flat_map (fun x => LittleEndianList.le_split (Z.to_nat bytes_per_word) (Zmod.unsigned x)) cells) = (4 * length cells)%nat.
  Proof.
    assert (E : Z.to_nat (bytes_per_word (width := 32)) = 4%nat) by (vm_compute; reflexivity).
    induction cells; [reflexivity|]. cbn [flat_map]. rewrite length_app, LittleEndianList.length_le_split, IHcells, E. cbn [length]. lia.
  Qed.

  (* the stack of sb bytes below the top of the RAM *)
  Definition stackLo (sb : Z) : word := bits.of_Z 32 (ramTop - sb).

  Lemma p32 : (2 ^ 32 = 4294967296)%Z. Proof. reflexivity. Qed.

  Lemma unsigned_codeBase : Zmod.unsigned codeBase = codeLo.
  Proof. unfold codeBase. apply bits.unsigned_of_Z_small. unfold codeLo. rewrite p32. lia. Qed.
  Lemma unsigned_dataBase : Zmod.unsigned dataBase = dataLo.
  Proof. unfold dataBase. apply bits.unsigned_of_Z_small. unfold dataLo. rewrite p32. lia. Qed.
  Lemma unsigned_ramTopW : Zmod.unsigned ramTopW = ramTop.
  Proof. unfold ramTopW. apply bits.unsigned_of_Z_small. unfold ramTop. rewrite p32. lia. Qed.
  Lemma unsigned_stackLo sb : 0 <= sb <= stackMax -> Zmod.unsigned (stackLo sb) = ramTop - sb.
  Proof. intros H. unfold stackLo. apply bits.unsigned_of_Z_small. unfold ramTop, stackMax in *. rewrite p32. lia. Qed.

  Lemma array_of_map (a : word) (bs : list byte) : Z.of_nat (length bs) <= 2 ^ 32 -> array ptsto (bits.of_Z 32 1) a bs (map.of_list_word_at a bs).
  Proof. intros H. exact (proj2 (array1_iff_eq_of_list_word_at a bs H (map.of_list_word_at a bs)) eq_refl). Qed.

  Lemma avail_of_bytes (sb : Z) : 0 <= sb <= stackMax ->
    mem_available (mem := mem) (stackLo sb) ramTopW (map.of_list_word_at (stackLo sb) (List.repeat (Byte.x00) (Z.to_nat sb))).
  Proof.
    intros H. unfold mem_available. exists (List.repeat (Byte.x00) (Z.to_nat sb)).
    apply sep_emp_l. split.
    - rewrite repeat_length, bits.unsigned_sub, unsigned_ramTopW, unsigned_stackLo by exact H.
      rewrite Z2Nat.id by lia. replace (ramTop - (ramTop - sb)) with sb by lia. rewrite Z.mod_small; [reflexivity|]. unfold stackMax in H. lia.
    - unfold ptsto_bytes. apply array_of_map. rewrite repeat_length, Z2Nat.id by lia. unfold stackMax in H. rewrite p32. lia.
  Qed.

  (* the image's own bytes *)
  Lemma image_bytes (cells : list word) (mH : mem) :
    imageAt cells mH -> array ptsto (bits.of_Z 32 1) dataBase (List.flat_map (fun x => LittleEndianList.le_split (Z.to_nat bytes_per_word) (Zmod.unsigned x)) cells) mH.
  Proof. intros H. apply (proj1 (cast_word_array_to_bytes _ _ _)). exact H. Qed.

  Theorem bootMem_exists (instrs : list Instruction) (cells : list word) (sw : Z) (mH : mem) :
    validInstructions iset instrs -> 0 <= 4 * sw <= stackMax -> 0 <= 4 * Z.of_nat (length cells) <= dataMax -> 0 <= 4 * Z.of_nat (length instrs) <= codeMax ->
    imageAt cells mH ->
    exists m, sep (sep (sep (sep (program codeBase instrs) (mem_available (stackLo (4 * sw)) ramTopW)) (emp True)) (emp True)) (eq mH) m /\
      dom (inMap (4 * Z.of_nat (length instrs)) (4 * Z.of_nat (length cells)) (4 * sw)) m /\
      exists mc, program codeBase instrs mc /\ dom (codeR (4 * Z.of_nat (length instrs))) mc.
  Proof.
    intros V Hs Hd Hc HI.
    set (sb := 4 * sw) in *. set (c := 4 * Z.of_nat (length instrs)) in *. set (d := 4 * Z.of_nat (length cells)) in *.
    pose proof (regions_apart c d sb ltac:(lia) ltac:(lia) ltac:(lia)) as (Acd & Acs & Ads).
    set (mc := map.of_list_word_at codeBase (instrencode instrs)).
    set (ms := map.of_list_word_at (stackLo sb) (List.repeat Byte.x00 (Z.to_nat sb))).
    assert (Lc : Z.of_nat (length (instrencode instrs)) = c) by (rewrite instrencode_length; subst c; lia).
    assert (Hmc : ptsto_bytes codeBase (instrencode instrs) mc) by (apply array_of_map; rewrite Lc, p32; unfold codeMax in Hc; lia).
    assert (Pc : program codeBase instrs mc).
    { apply (program_of_bytes instrs codeBase); [|exact V|exact Hmc]. rewrite unsigned_codeBase. reflexivity. }
    assert (Dc : dom (codeR c) mc).
    { eapply dom_mono; [eapply bytes_dom; [exact Hmc|]|]. - rewrite unsigned_codeBase, Lc, p32. unfold codeLo, codeMax in *. lia.
      - intros z Hz. rewrite unsigned_codeBase, Lc in Hz. unfold codeR. exact Hz. }
    assert (Pa : mem_available (stackLo sb) ramTopW ms) by (apply avail_of_bytes; lia).
    assert (Hms : array ptsto (bits.of_Z 32 1) (stackLo sb) (List.repeat Byte.x00 (Z.to_nat sb)) ms) by (apply array_of_map; rewrite repeat_length, Z2Nat.id, p32 by lia; unfold stackMax in Hs; lia).
    assert (Ds : dom (stackR sb) ms).
    { eapply dom_mono; [eapply bytes_dom; [exact Hms|]|].
      - rewrite repeat_length, Z2Nat.id by lia. rewrite unsigned_stackLo by lia. rewrite p32. unfold ramTop, stackMax in *. lia.
      - intros z Hz. rewrite repeat_length, Z2Nat.id in Hz by lia. rewrite unsigned_stackLo in Hz by lia. unfold stackR. lia. }
    assert (Hmh : array ptsto (bits.of_Z 32 1) dataBase (List.flat_map (fun x => LittleEndianList.le_split (Z.to_nat bytes_per_word) (Zmod.unsigned x)) cells) mH) by exact (image_bytes cells mH HI).
    assert (Dh : dom (dataR d) mH).
    { eapply dom_mono; [eapply bytes_dom; [exact Hmh|]|].
      - rewrite image_bytes_length, unsigned_dataBase, p32. unfold dataLo, dataMax in *. lia.
      - intros z Hz. rewrite image_bytes_length, unsigned_dataBase in Hz. unfold dataR. lia. }
    set (m1 := map.putmany mc ms).
    assert (Dcs : map.disjoint mc ms) by (eapply dom_disjoint; [exact Dc|exact Ds|exact Acs]).
    assert (Dm1 : dom (fun z => codeR c z \/ stackR sb z) m1) by exact (dom_putmany _ _ _ _ Dc Ds).
    assert (D1h : map.disjoint m1 mH) by (eapply dom_disjoint; [exact Dm1|exact Dh|]; intros z [A|A] B; [exact (Acd z A B)|exact (Ads z B A)]).
    exists (map.putmany m1 mH). split.
    - assert (SPA : sep (program codeBase instrs) (mem_available (stackLo sb) ramTopW) m1).
      { exists mc, ms. split; [split; [reflexivity|exact Dcs]|]. split; [exact Pc|exact Pa]. }
      exists m1, mH. split; [split; [reflexivity|exact D1h]|].
      split; [|reflexivity].
      exact (proj2 (sep_emp_True_r _ m1) (proj2 (sep_emp_True_r _ m1) SPA)).
    - split.
      + eapply dom_mono; [exact (dom_putmany _ _ _ _ Dm1 Dh)|]. intros z Hz. cbv beta in Hz. unfold inMap. tauto.
      + exists mc. split; [exact Pc|exact Dc].
  Qed.
End Boot.
