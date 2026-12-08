(* Alpha.BackendRiscv.Reference (item riscv-realization; owner:riscv-reference-root, architect:riscv-end-to-end (6)): THE REFERENCE IMPLEMENTATION AND PROOF OF CONCEPT OF A BACKEND, at the application. It is not the framework's required or only target; other backends remain adapters behind the contract.
   The machine is the 32-bit RISC-V of the FE310 memory map (RV32IM, the multiply of WordIR being the M extension), with the closure's sorted-list maps for the memory, the registers and the names. Fits a is what an application is asked, by computation and nothing else, for the RISC-V Backend to take its word core: the four conditions, each a boolean equal to true (the fit at the width 32 for any image and any arguments, the encodings of the compiled program, its sizes against the memory map, and at most eight words each way), with the compilation of its program and its computed result. riscvBackendApp a is then the Backend of the word core of a. *)
From Stdlib Require Import List ZArith String Bool.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32 Map.SortedListString Map.SortedListWord Map.SortedListZ Datatypes.Result.
From riscv.Spec Require Import Decode.
From riscv.Utility Require Import Utility bverify.
From compiler Require Import MMIO Pipeline FlatToRiscvCommon.
From Alpha.Arch Require Import Backend_units.Backend__Backend AppSyntax_units.AppSyntax__Syntax AppToMachine_units.AppToMachine__Cores.
From Alpha.BackendRiscv Require Import MemMap Accept AppProg.

Definition refMem : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 Init.Byte.byte.
Definition refRegs : map.map Z (bits 32) := SortedListZ.map (bits 32).
Definition refSk : forall T : Type, map.map string T := SortedListString.map.
Definition refBW : bitwidth_iset 32 RV32IM := eq_refl.

#[universes(template=no)] Record Fits {S F A Fo : Type} (a : App S F A Fo) : Type := mkFits {
  fHfit : appFitB a = true;
  fHports : appPortsB a = true;
  fInstrs : list Instruction; fFinfo : list (string * Z); fReq : Z;
  fHvalid : Pipeline.valid_src_funs (funsOf (appProg a fHfit fHports)) = true;
  fHcomp : @Pipeline.compile 32 BW32 refSk RV32IM refBW (@MMIO.compile_ext_call refSk) (funsOf (appProg a fHfit fHports)) = Success (fInstrs, fFinfo, fReq);
  fHbv : bvalidInstructions RV32IM fInstrs = true;
  fHsz : sizesFit (4 * Z.of_nat (length fInstrs)) (Z.of_nat (length (imgOf (appProg a fHfit fHports)))) fReq = true }.

Definition riscvBackendApp {S F A Fo : Type} (a : App S F A Fo) (f : Fits a) : Backend (wordCore a) :=
  @riscvBackendOf refMem (SortedListWord.ok 32 Init.Byte.byte) refRegs (SortedListZ.ok (bits 32)) refSk (fun T => SortedListString.ok T)
    RV32IM refBW (appProg a (fHfit a f) (fHports a f)) (fInstrs a f) (fFinfo a f) (fReq a f) (fHvalid a f) (fHcomp a f) (fHbv a f) (fHsz a f).
