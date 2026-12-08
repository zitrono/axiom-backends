(* Alpha.BackendRiscv.Accept (item riscv-accepts-wordir; architect:riscv-end-to-end (3), (5), architect:adapter-boot-exists, architect:inputs-by-location (2b), architect:refine-fits): the RISC-V Backend of a WordIR program.
   A WORDIR PROGRAM (WProg) is the data of programCore (WordIR__ProgramCore): the entries, their code, the locations of the arguments and of the answer's cells, the widths of the answers, and the initial image. It names no application. Its numbering of locals, its entry names and the start image are lemmas proved once, in the framework and in the adapter; what a program must pass is FOUR COMPUTED CONDITIONS, each a boolean equal to true:
     (1) the width fit: every entry fits at the width 32, from an image of the length Len with cells at most M and locals at most 2^32 - 1 (arguments anywhere below 2^32), by WordFit.fitProg (field wFit);
     (2) the encodings: every instruction of the compiled bedrock2 program is a valid encoding, bvalidInstructions (the parameter Hbv of riscvBackendOf);
     (3) the sizes against the memory map: sizesFit (the parameter Hsz);
     (4) the convention: every entry takes at most eight argument words and the answer has at most eight cells, and at least one (field wPorts).
   riscvBackendOf P is the Backend of the program: its source is the core of P, its Lowering the adapter's Lowering of the compiled functions composed with the front's Refine, its Loader the calling convention carried through the Refine, its outcomes those of the machine. It states no cost. There is no Backend that accepts one bedrock2 core by equality. *)
From Stdlib Require Import List ZArith String Lia Arith Bool.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32.
From riscv.Spec Require Import Decode.
From riscv.Utility Require Import Utility bverify.
From compiler Require Import MMIO Pipeline FlatToRiscvCommon.
From bedrock2 Require FE310CSemantics.
From Alpha.Arch Require Import Backend_units.Backend__Backend Backend_units.Backend__Core WordIR_units.WordIR__WordIR WordIR_units.WordIR__ProgramCore.
From Alpha.ArchKit Require Import WordIR_units.WordIR__WordFit.
From Alpha.Arch Require Import AppCompile_units.AppCompile__Compile.
From Alpha.BackendRiscv Require Import MemMap Boot Front FrontRefine Fit Inst Naming.

Record WProg : Type := mkWProg {
  wE : Type; wdx : forall a b : wE, {a = b} + {a <> b}; wcode : wE -> Cm; winit : list nat -> Prop; woutAt : nat -> nat; wansLen : nat -> nat;
  war : wE -> nat; wents : list wE; wR : nat; wx0 : list nat; wLen : N; wM : N;
  (* proved once *)
  wHans : forall t, (wansLen t <= wR)%nat;
  wHinit : forall x, winit x <-> x = wx0;
  wHx0 : Inv wLen wM 0%N (wx0, fun _ => 0%nat);
  (* computed, per program *)
  wFit : forallb (fun e => fitProg 32 wLen wM 4294967295%N (wcode e)) (nodup wdx wents) = true;
  wPorts : (forallb (fun e => Nat.leb (war e) 8) (nodup wdx wents) && Nat.leb 1 wR && Nat.leb wR 8)%bool = true }.

(* the locations of the arguments are the binders' locals of the compile (bLoc), injective (Naming.bLoc_inj); the entries are those of the list without repetition, and the function of an entry is named by its position among them (Naming.entryName), so the names differ (Naming.entryName_nodup): neither is a field to supply *)
Definition winAt (P : WProg) : nat -> nat := bLoc.
Definition wes (P : WProg) : list (wE P) := nodup (wdx P) (wents P).
Definition wnm (P : WProg) : wE P -> string := entryName (wdx P) (wes P).
Lemma wHin (P : WProg) : forall a b, winAt P a = winAt P b -> a = b. Proof. exact bLoc_inj. Qed.
Lemma wHnm (P : WProg) : NoDup (List.map (wnm P) (wes P)). Proof. exact (entryName_nodup (wdx P) (wes P) (NoDup_nodup _ _)). Qed.

Definition coreOf (P : WProg) : Core := programCore (wcode P) (winit P) (winAt P) (woutAt P) (wansLen P).
Definition funsOf (P : WProg) := FrontRefine.functions (wcode P) (winAt P) (woutAt P) (wnm P) (war P) (wes P) (wR P).
Definition imgOf (P : WProg) : list (bits 32) := map wn (wx0 P).

Section Accept.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}
          {Registers : map.map Z (bits 32)} {Registers_ok : map.ok Registers}
          {sk : forall T : Type, map.map string T} {sk_ok : forall T, map.ok (sk T)}
          {iset : InstructionSet} {BWM : bitwidth_iset 32 iset}.
  Context (P : WProg) (instrs : list Instruction) (finfo : list (string * Z)) (req_stack_size : Z)
          (Hvalid : Pipeline.valid_src_funs (funsOf P) = true)
          (Hcomp : Pipeline.compile (@MMIO.compile_ext_call sk) (funsOf P) = Result.Success (instrs, finfo, req_stack_size))
          (Hbv : bvalidInstructions iset instrs = true)
          (Hsz : sizesFit (4 * Z.of_nat (length instrs)) (Z.of_nat (length (imgOf P))) req_stack_size = true).

  Lemma ports_facts : (forall e, In e (wes P) -> (war P e <= 8)%nat) /\ (1 <= wR P <= 8)%nat.
  Proof.
    pose proof (wPorts P) as H. rewrite !andb_true_iff in H. destruct H as ((H1 & H2) & H3). apply Nat.leb_le in H2, H3. split; [|lia].
    intros e He. rewrite forallb_forall in H1. apply Nat.leb_le. exact (H1 e He).
  Qed.

  Lemma fit_facts : forall e, In e (wes P) -> fitProg 32 (wLen P) (wM P) 4294967295%N (wcode P e) = true.
  Proof. intros e He. pose proof (wFit P) as H. rewrite forallb_forall in H. exact (H e He). Qed.

  Lemma len_facts : (4 * Z.of_nat (length (wx0 P)) <= dataMax)%Z.
  Proof. apply sizesFit_iff in Hsz. unfold imgOf in Hsz. rewrite length_map in Hsz. lia. Qed.

  (* THE BACKEND OF THE PROGRAM *)
  Definition riscvBackendOf : Backend (coreOf P) :=
    @Inst.riscvBackend mem mem_ok Registers Registers_ok sk sk_ok iset BWM (funsOf P) instrs finfo req_stack_size Hvalid Hcomp (imgOf P) Hbv Hsz (coreOf P)
      (@FrontRefine.frontRefine mem mem_ok sk sk_ok (@bedrock2.FE310CSemantics.leakage_ext_spec mem) (wE P) (wcode P) (winit P) (winAt P) (woutAt P) (wansLen P) (wnm P) (war P) (wes P) (wR P) (wx0 P) (wLen P) (wM P)
        (wHin P) (wHnm P) (proj1 ports_facts) (proj2 ports_facts) (wHans P) (wHinit P) len_facts fit_facts (wHx0 P)).
End Accept.
