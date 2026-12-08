(* Alpha.BackendRiscv.Table (item riscv-realization; architect:riscv-end-to-end (6)): the facts of the acceptance table, computed for an application. The table is printed over the list of the applications of the library (proof/reach, AcceptPrint): per application, the four computed conditions with the first bound that failed, and whether the application is accepted. Nothing here is a condition the root assumes: the root's Fits record is built from the same booleans.
   The four conditions, as the table words them:
     fits for any image and any arguments (L = M = 2^32 - 1): the fit at the width 32 of every compiled form, from cells at most 2^32 - 1 and locals at most 2^32 - 1; when it fails, the first form and the bound (the largest of the bound of the cells and the bound of the locals after the form) that reached 2^32 or more;
     encodings: every instruction of the compiled bedrock2 program is a valid encoding, bvalidInstructions, with the count of instructions;
     sizes: the code, the image and the stack against the memory map, sizesFit, with the cells of the image and the words of the stack the compile asks;
     ports: every entry takes at most eight argument words and the answer has from one to eight cells, with the largest arity and the cells of the answer.
   The compilation itself is a fifth fact, shown beside: the closure's pipeline accepts the program (valid_src_funs, compile). *)
From Stdlib Require Import List ZArith String Bool Arith.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32 Datatypes.Result.
From riscv.Spec Require Import Decode.
From riscv.Utility Require Import Utility bverify.
From compiler Require Import MMIO Pipeline FlatToRiscvCommon.
From Alpha.Arch Require Import WordIR_units.WordIR__WordIR.
From Alpha.ArchKit Require Import WordIR_units.WordIR__WordFit.
From Alpha.Arch Require Import AppSyntax_units.AppSyntax__Finite AppSyntax_units.AppSyntax__Syntax AppCompile_units.AppCompile__Compile AppToMachine_units.AppToMachine__Cores.
From Alpha.BackendRiscv Require Import MemMap FrontRefine Naming AppProg Reference.

Section Table.
  Context {S F A Fo : Type} (a : App S F A Fo).
  Definition appEntries : list F := nodup (@dec F (finF a)) (@enum F (finF a)).
  (* the functions of the compiled program of the application: those of its program (Accept.funsOf at appProg) *)
  Definition appFuns : list (string * (list string * list string * Syntax.cmd.cmd)) :=
    FrontRefine.functions (compileForm a) bLoc ansLoc (entryName (@dec F (finF a)) appEntries) (appArity a) appEntries (appR a).

  Definition compiledProgram := @Pipeline.compile 32 BW32 refSk RV32IM refBW (@MMIO.compile_ext_call refSk) appFuns.

  (* the first form that does not fit, with the bounds of the cells and of the locals after it *)
  Fixpoint firstMiss (l : list F) (i : nat) : option (nat * N * N) :=
    match l with
    | [] => None
    | f :: r => let q := absC (Wof 32) (appLen a) (compileForm a f) (appBound) 4294967295%N in
        if abOk q && N.leb (abM q) appBound then firstMiss r (Datatypes.S i) else Some (i, abM q, abL q)
    end.

  Record Facts : Type := mkFacts {
    afFit : bool; afMiss : option (nat * N * N);
    afPorts : bool; afArity : nat; afCells : nat;
    afValid : bool; afCompiled : bool; afInstrs : nat; afEnc : bool; afSz : bool; afImg : nat; afStack : Z; afCode : Z }.

  Definition facts : Facts :=
    let valid := Pipeline.valid_src_funs appFuns in
    let maxAr := fold_left Nat.max (List.map (appArity a) appEntries) 0%nat in
    match compiledProgram with
    | Success (instrs, finfo, req) =>
        mkFacts (appFitB a) (firstMiss appEntries 0%nat) (appPortsB a) maxAr (appR a) valid true (List.length instrs)
          (bvalidInstructions RV32IM instrs) (sizesFit (4 * Z.of_nat (List.length instrs)) (Z.of_nat (List.length (appX0 a))) req) (List.length (appX0 a)) req (4 * Z.of_nat (List.length instrs))
    | Failure _ =>
        mkFacts (appFitB a) (firstMiss appEntries 0%nat) (appPortsB a) maxAr (appR a) valid false 0%nat false false (List.length (appX0 a)) 0%Z 0%Z
    end.

  Definition accepted : bool := afFit facts && afPorts facts && afValid facts && afCompiled facts && afEnc facts && afSz facts.
End Table.
