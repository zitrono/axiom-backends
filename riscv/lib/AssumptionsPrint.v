(* The input of the assumptions check (dune of this directory): Rocq prints the assumptions of the instance side, the assumptions of the libraryAxioms of TrustedBase.v (the two extensionality axioms), and the scope sentence. A dune diff action compares the first two prints with each other and the scope sentence with expected-scope.txt. The reading of the RISC-V ISA specification is the closure's run1, a definition and not an assumption (row 3 of TrustedBase.v). *)
From Stdlib Require Import String.
From Alpha.BackendRiscv Require Import Fit Inter Inst Scope Witness Boot Instance Front FrontRefine Accept Reference RiscvRoot TrustedBase.
Definition instance_side_out := (@Fit.fitLowering, @Fit.loaderD, @Inst.hasOutcomes_true, @Inter.mmio_step_inter, @Inter.mmio_step_ne, @Witness.toy_valid, @Witness.toy_comp, @Witness.toy_encodings, @Witness.toy_sizes, @Witness.toyBackend, @Boot.bootMem_exists, @Fit.boot_exists, @Fit.boot_back, @Instance.mmio_valid_boot, @FrontRefine.frontRefine, @FrontRefine.fwd_step, @Front.tC_exec, @RiscvRoot.referenceClaim).
Redirect "assumptions_backend" Print Assumptions instance_side_out.
Redirect "allowance_backend" Print Assumptions TrustedBase.libraryAxioms.
Redirect "scope_backend" Compute scope.
