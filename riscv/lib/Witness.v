(* Alpha.BackendRiscv.Witness (item riscv-backend, condition 1 of ruling architect:riscv-close-conditions; item riscv-accepts-wordir): the Backend of a WordIR program is inhabited. The program is a toy of one entry with no application in it: the entry copies its argument to the cell of the answer. Its four computed conditions are decided by computation, its compilation by the closure's pipeline; nothing here is authored but the data of the toy and the proofs that compute. *)
From Stdlib Require Import List ZArith String Bool.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32 Map.SortedListString Map.SortedListWord Map.SortedListZ Datatypes.Result.
From riscv.Spec Require Import Decode.
From riscv.Utility Require Import Utility bverify.
From compiler Require Import MMIO Pipeline FlatToRiscvCommon.
From Alpha.Arch Require Import Backend_units.Backend__Backend Backend_units.Backend__Core WordIR_units.WordIR__WordIR WordIR_units.WordIR__ProgramCore.
From Alpha.ArchKit Require Import WordIR_units.WordIR__WordFit.
From Alpha.BackendRiscv Require Import MemMap Accept.
Local Open Scope string_scope.

Definition mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 Init.Byte.byte.
Definition regs32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Definition sk : forall T : Type, map.map string T := SortedListString.map.
Definition toyBW : bitwidth_iset 32 RV32I := eq_refl.

Definition toy : WProg.
Proof.
  refine (mkWProg unit (fun a b => left (match a, b with tt, tt => eq_refl end)) (fun _ => CSet 1%nat (EL 0%nat)) (fun x => x = [0%nat]) (fun j => S j) (fun _ => 1%nat)
    (fun _ => 1%nat) [tt] 1%nat [0%nat] 1%N 0%N _ _ _ _ _).
  - intros t. cbn. lia.
  - intros x. split; intros H; exact H.
  - split; [reflexivity|]. split; [intros e He; destruct He as [He|He]; [subst e; vm_compute; discriminate|destruct He]|]. intros i. cbn. lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Defined.

Definition toyOut : list Instruction * list (string * Z) * Z :=
  match @Pipeline.compile 32 BW32 sk RV32I toyBW (@MMIO.compile_ext_call sk) (funsOf toy) with
  | Success r => r
  | Failure _ => (nil, nil, 0%Z)
  end.

Lemma toy_valid : Pipeline.valid_src_funs (funsOf toy) = true. Proof. vm_compute. reflexivity. Qed.
Lemma toy_comp : @Pipeline.compile 32 BW32 sk RV32I toyBW (@MMIO.compile_ext_call sk) (funsOf toy) = Success toyOut. Proof. vm_compute. reflexivity. Qed.
(* the computed conditions beside the fit: every instruction a valid encoding, and the sizes within the memory map *)
Lemma toy_encodings : bvalidInstructions RV32I (fst (fst toyOut)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma toy_sizes : sizesFit (4 * Z.of_nat (length (fst (fst toyOut)))) (Z.of_nat (length (imgOf toy))) (snd toyOut) = true. Proof. vm_compute. reflexivity. Qed.

Definition toyBackend : Backend (coreOf toy) :=
  @riscvBackendOf mem32 (SortedListWord.ok 32 Init.Byte.byte) regs32 (SortedListZ.ok (bits 32)) sk (fun T => SortedListString.ok T)
    RV32I toyBW toy (fst (fst toyOut)) (snd (fst toyOut)) (snd toyOut) toy_valid toy_comp toy_encodings toy_sizes.

