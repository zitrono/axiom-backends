(* Alpha.BackendRiscv.RiscvRoot (item riscv-realization; owner:riscv-reference-root; architect:riscv-end-to-end (6); architect:cost-leaves-contract): the root statement of the RISC-V Backend. *)
From Alpha.Arch Require Import AppSyntax_units.AppSyntax__Syntax AppToMachine_units.AppToMachine__Cores AppToMachine_units.AppToMachine__Realization AppToMachine_units.AppToMachine__RealizationRuns.
From Alpha.BackendRiscv Require Import Reference.

(* THE RISC-V ROOT, THE REFERENCE IMPLEMENTATION AND PROOF OF CONCEPT OF A BACKEND. It is not the framework's required or only target: other backends remain adapters behind the contract. For every value of App whose compiled program meets the four computed conditions (Fits a: the fit at the width 32 for any image and any arguments, L = M = 2^32 - 1; the encodings of the compiled bedrock2 program; its sizes against the memory map; at most eight words each way; each a boolean equal to true, with the compilation of the program), the RISC-V Backend of the application's word core, riscvBackendApp, exists, and Realization and RealizationRuns hold at it. Behaviour only: the contract carries no cost. Nothing is stated at an application; an application that does not fit is still an application and has no such Backend. *)
Definition RiscvRoot : Prop :=
  forall (S F A Fo : Type) (a : App S F A Fo) (f : Fits a),
    Realization a (riscvBackendApp a f) /\ RealizationRuns a (riscvBackendApp a f).

Theorem riscv_root : RiscvRoot.
Proof.
  intros S F A Fo a f. split; [exact (realization_forward a (riscvBackendApp a f)) | exact (realization_runs a (riscvBackendApp a f))].
Qed.

(* ======================= The reference claim ======================= *)

(* THE REFERENCE CLAIM (item riscv-realization; architect:reference-claim-apart): one value of a record type whose fields are root statements, each field's value its proof, in the adapter's library, which stays a leaf that the root library never imports. The claim of the root library rests on the kernel's primitives alone and is unchanged; this one rests also on the two extensionality axioms of the compiler's proofs, which the given lists, and its print of assumptions is the adapter's own check (assumptions.ok), which already lists riscv_root. It is the reference implementation and proof of concept of a backend, behaviour only, not the framework's required or only target. *)
Record ReferenceStatements : Prop := mkReferenceStatements { riscv_root_field : RiscvRoot }.

Definition referenceClaim : ReferenceStatements := mkReferenceStatements riscv_root.
