(* Alpha.BackendRiscv.Compiler: compiler.Pipeline.compiler_correct packaged as one simulation statement with its cost clause (item f-bedrock2-prep, BEDROCK2-PLAN.md 5.4.3), in closure terms only.
   The statement is the type of the closure's own lemma, taken by `type of`, so it is the closure's statement and cannot drift from it: for every program that compiles, from every source run of a
   function (the omnisemantic `exec` with its leakage and metric log) that reaches a postcondition, every RISC-V machine set up for the call runs (`runsTo` over the machine's step) to a machine
   that satisfies the postcondition, returns to the caller, keeps the machine invariant, and whose metric increase is within the source run's (`CostClause`). The cell width is the parameter `width`
   (the word type is `bits width`, upstream's Stdlib Zmod word): nothing here fixes it. The proof is the closure's lemma itself; nothing of the compiler is proved here. *)
From compiler Require Import Pipeline.
Require bedrock2.MetricLogging riscv.Platform.MetricLogging.
From compiler Require Import MetricsToRiscv.

Definition CompilerSimulation : Type := ltac:(let T := type of (@compiler_correct) in exact T).

Theorem compiler_simulation : CompilerSimulation.
Proof. exact (@compiler_correct). Qed.
