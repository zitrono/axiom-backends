(* Alpha.BackendRiscv.Inst: the RISC-V instance of the landed Backend record (Alpha.Arch.Backend) for bedrock2 source cores, at the closure's concrete primitives: width 32, MetricMinimalMMIOPrimitivesParams with the FE310 MMIO spec,
   the FE310 leakage ext_spec of the source, compile_ext_call of compiler.MMIO (its compile_ext_call_correct). The program (functions, its compilation, the frame addresses) and the memory and register maps stay parameters of the section.
   The contract has no validity of target states (architect:backend-validity-retire): outcomes are owed at every machine, and StepInter and no-miracle are proved for every machine in Inter.v. *)
From Stdlib Require Import List ZArith String.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32.
From riscv.Spec Require Import Decode Machine Primitives MetricPrimitives.
From riscv.Platform Require Import Run RiscvMachine MetricRiscvMachine MinimalMMIO MetricMinimalMMIO MetricMaterializeRiscvProgram FE310ExtSpec.
From riscv.Utility Require Import Utility Monads FreeMonad.
From bedrock2 Require Import FE310CSemantics.
From compiler Require Import MMIO Pipeline FlatToRiscvCommon.
From riscv.Utility Require Import bverify.
From Alpha.Arch Require Import Backend_units.Backend__Backend Backend_units.Backend__Core AppToMachine_units.AppToMachine__Refine.
From Alpha.BackendRiscv Require Import Ab Fit Inter Instance MemMap Boot.

Section Inst.
  Local Notation W := 32%Z.
  Context {mem : map.map (bits W) byte} {mem_ok : map.ok mem}
          {Registers : map.map Z (bits W)} {Registers_ok : map.ok Registers}
          {sk : forall T : Type, map.map string T} {sk_ok : forall T, map.ok (sk T)}
          {iset : InstructionSet} {BWM : bitwidth_iset W iset}.
  Local Notation M := (free.free (@MetricMaterializeRiscvProgram.action W BW32) (@MetricMaterializeRiscvProgram.result W BW32)).
  Local Notation PRP := (@MetricMinimalMMIOPrimitivesParams W BW32 mem Registers (@FE310_mmio W BW32 mem)).

  (* the target step is conjunctive: a strongest outcome exists for every step that holds, at every machine *)
  Lemma tgt_strong_exists (t : MetricRiscvMachine) (P : MetricRiscvMachine -> list (bits W) -> Prop) :
    @Fit.tgtStep mem Registers M _ _ PRP iset t tt P ->
    exists t' r, forall Q, @Fit.tgtStep mem Registers M _ _ PRP iset t tt Q -> Q t' r.
  Proof.
    intros HP.
    set (I := { Q : MetricRiscvMachine -> list (bits W) -> Prop | @Fit.tgtStep mem Registers M _ _ PRP iset t tt Q }).
    destruct (mmio_step_ne _ _ _ (mmio_step_inter (mmio_spec := @FE310_mmio W BW32 mem) _ t I (exist _ P HP) (fun i _ s => proj1_sig i s _) (fun i => proj2_sig i))) as (x & s & Hs).
    exists s. eexists. intros Q HQ. exact (Hs (exist _ Q HQ)).
  Qed.

  Context (functions : list (string * (list string * list string * Syntax.cmd.cmd)))
          (instrs : list Instruction) (finfo : list (string * Z)) (req_stack_size : Z)
                    (Hvalid : Pipeline.valid_src_funs functions = true)
          (Hcomp : Pipeline.compile (@MMIO.compile_ext_call sk) functions = Result.Success (instrs, finfo, req_stack_size))
          (img : list (bits W))
          (Hbv : bvalidInstructions iset instrs = true)
          (Hsz : sizesFit (4 * Z.of_nat (length instrs)) (Z.of_nat (length img)) req_stack_size = true).

  Local Notation TGT := (@Fit.tgtCore mem Registers M _ _ PRP (@MetricMinimalMMIOSatisfiesPrimitives W BW32 mem Registers (@FE310_mmio W BW32 mem) mem_ok) iset BWM instrs req_stack_size img).

  Lemma hasOutcomes_true : HasOutcomes TGT.
  Proof.
    intros t q P HP. destruct q. destruct (tgt_strong_exists t P HP) as (t' & r & H). exists t', r. exact H.
  Qed.

  (* the Backend of a WordIR program: the adapter's machine and lowering for the compiled functions, pulled back along a Refine of the program's core by the compiled program's source core *)
  Definition riscvBackend {C : Core} (R : Refine C (@Fit.srcCore mem sk (@FE310CSemantics.leakage_ext_spec mem) functions img)) : Backend C :=
    @Fit.frontBackend mem sk (@FE310CSemantics.leakage_ext_spec mem) mem_ok sk_ok (@FE310CSemantics.leakage_ext_spec_ok mem)
      Registers M _ _ PRP Registers_ok (@MetricMinimalMMIOSatisfiesPrimitives W BW32 mem Registers (@FE310_mmio W BW32 mem) mem_ok) iset BWM
      (@MMIO.compile_ext_call sk) (@MMIO.leak_ext_call sk)
      (fun resvars extcall argvars => @MMIO.compile_ext_call_correct iset BWM mem mem_ok Registers Registers_ok sk sk_ok resvars extcall argvars)
      (fun _ _ _ _ _ _ => eq_refl)
      functions instrs finfo req_stack_size Hvalid Hcomp img Hbv Hsz
      (@Instance.mmio_valid_boot mem mem_ok Registers)
      (@Instance.mmio_valid_frame W BW32 mem Registers (@FE310_mmio W BW32 mem))
      C R hasOutcomes_true.
End Inst.
