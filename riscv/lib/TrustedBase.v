(* The trusted base of this backend, in one file: what the proof of the RISC-V instance rests on and does not prove. Four things, nothing else:
   1. the two library axioms of the Stdlib that the bedrock2 compiler's proofs rest on (libraryAxioms; the assumptions check compares the print of the instance side against the print of this list);
   2. the bedrock2 compiler and the RISC-V semantics, as libraries whose theorems are used;
   3. the reading of the RISC-V ISA specification that the instance rests on (riscv-coq's run1);
   4. the processor implements the RISC-V ISA.
   Rows 2 to 4 are text: a human reads each; no detector exists for them. The framework's own trusted base (the Rocq kernel, the pinned toolchain, the axiom check) is that of the pinned framework release and is not restated here. *)
From Stdlib Require Import Strings.String.
From Stdlib Require Import Logic.FunctionalExtensionality Logic.PropExtensionality.
Local Open Scope string_scope.

(* an axiom named by a term, so that Print Assumptions of the list prints the axioms the terms rest on *)
Inductive AxiomRef : Type := AxTerm : forall {A : Type}, A -> AxiomRef.

(* the axioms of the Stdlib that the bedrock2 compiler's proofs rely on; no file of this repository states or uses either directly, and of the root statements only the reference root rests on them *)
Definition libraryAxioms : list AxiomRef :=
  cons (AxTerm (@functional_extensionality_dep)) (cons (AxTerm propositional_extensionality) nil).

(* the rows, each a trusted step that is not proved: the sentence and its detector *)
Definition trustedRows : list (string * string) :=
  ("the bedrock2 compiler and the RISC-V semantics, as libraries whose theorems are used (pins: bedrock2 757f17c608, coqutil 4c399b76, riscv-coq 45dc8dfc, installed in the build image)", "detector: none; a human reads it.") ::
  ("the bedrock2 compiler's proofs rely on functional_extensionality_dep and propositional_extensionality (libraryAxioms above)", "detector: the assumptions check of this repository, which compares the print of the instance side with the print of libraryAxioms.") ::
  ("the reading of the RISC-V ISA specification that the proved backend instance rests on is riscv-coq's run1 (library riscv.Platform.Run) over MetricMinimalMMIO with the FE310 external-call specification: the instruction set the lowering targets is the one run1 executes", "detector: none; a human reads run1 against the ISA specification.") ::
  ("the processor implements the RISC-V ISA", "detector: none; a human reads it.") ::
  nil.
