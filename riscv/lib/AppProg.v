(* Alpha.BackendRiscv.AppProg (item riscv-realization; architect:riscv-end-to-end (6), architect:clamp-not-path-sensitivity): the WordIR program of an application, whose facts are proved once for every application.
   The program of an application is its word core: the compiled forms as entries, the locations of the arguments and of the answer's cells as the compile numbers them, the widths of the answers from the word core (ansLen), and THE ONE START IMAGE, the image of the meaning's startState, taken from the word core (an application supplies none). The invariant of the fit holds of that image: its cells are all 0, and the fit is checked for ANY IMAGE AND ANY ARGUMENTS, the cells at most 2^32 - 1 and the locals at most 2^32 - 1 (L = M = 2^32 - 1). The bound of the answer's cells is the largest width of an answer. What an application is asked, per application and by computation, is the fit (field Hfit), the encodings and the sizes of its compiled program (the Fits record of Reference), and that an entry takes at most eight words and the answer has at most eight cells (Hports). *)
From Stdlib Require Import List ZArith Arith Lia Bool.
Import ListNotations.
From Alpha.Arch Require Import WordIR_units.WordIR__WordIR.
From Alpha.ArchKit Require Import WordIR_units.WordIR__WordFit.
From Alpha.Arch Require Import AppSyntax_units.AppSyntax__Finite AppSyntax_units.AppSyntax__Syntax AppMeaning_units.AppMeaning__Meaning AppLayout_units.AppLayout__Folds.
From Alpha.Arch Require Import AppCompile_units.AppCompile__Compile AppToMachine_units.AppToMachine__Cores.
From Alpha.BackendRiscv Require Import Accept.

Section AppProg.
  Context {S F A Fo : Type} (a : App S F A Fo).

  Definition appX0 : list nat := image (appSig a) (finFo a) (startState (appSig a)).
  (* the largest width of an answer: the tags are 0 and one for each answer of the carrier *)
  Definition appR : nat := fold_left Nat.max (List.map (ansLen a) (seq 0 (Datatypes.S (List.length (@enum A (finA a)))))) 1%nat.
  Definition appArity (f : F) : nat := List.length (sWho (appSig a) f :: sSlots (appSig a) f).
  Definition appLen : N := N.of_nat (List.length appX0).
  Definition appBound : N := 4294967295%N.

  (* the start image is all zeros: every fold is none at every key *)
  Lemma imgIn_start_zero (l : list Fo) : forall e, In e (imgIn (appSig a) (startState (appSig a)) l) -> e = 0%nat.
  Proof.
    induction l as [|g r IH]; intros e H; cbn [imgIn] in H; [destruct H|].
    apply in_app_iff in H. destruct H as [H|H]; [|exact (IH e H)].
    apply in_map_iff in H. destruct H as (i & <- & _). reflexivity.
  Qed.

  Lemma appX0_Inv : Inv appLen appBound 0%N (appX0, fun _ => 0%nat).
  Proof.
    split; [reflexivity|]. split.
    - intros e He. unfold appX0, image in He. rewrite (imgIn_start_zero _ e He). cbn. lia.
    - intros i. cbn. lia.
  Qed.

  Lemma fold_max_ge (l : list nat) : forall (i x : nat), (i <= fold_left Nat.max l i)%nat /\ (In x l -> (x <= fold_left Nat.max l i)%nat).
  Proof.
    induction l as [|y r IH]; intros i x; cbn [fold_left]; [split; [lia|intros []]|].
    destruct (IH (Nat.max i y) x) as [H1 H2]. split; [lia|]. intros [<-|Hx]; [lia|exact (H2 Hx)].
  Qed.

  Lemma appAns_le : forall t, (ansLen a t <= appR)%nat.
  Proof.
    intros t. unfold appR. destruct (Nat.lt_ge_cases t (Datatypes.S (List.length (@enum A (finA a))))) as [Ht|Ht].
    - apply (proj2 (fold_max_ge _ 1%nat (ansLen a t))). apply in_map_iff. exists t. split; [reflexivity|apply in_seq; lia].
    - assert (Hl : ansLen a t = 1%nat).
      { unfold ansLen. destruct t as [|k]; [reflexivity|]. rewrite (proj2 (nth_error_None (@enum A (finA a)) k) ltac:(lia)). reflexivity. }
      rewrite Hl. exact (proj1 (fold_max_ge _ 1%nat 1%nat)).
  Qed.

  (* the acceptance conditions that are computed per application and are not about the compiled bedrock2 program: the fit and the convention *)
  Definition appFitB : bool := forallb (fun e => fitProg 32 appLen appBound 4294967295%N (compileForm a e)) (nodup (@dec F (finF a)) (@enum F (finF a))).
  Definition appPortsB : bool := (forallb (fun e => Nat.leb (appArity e) 8) (nodup (@dec F (finF a)) (@enum F (finF a))) && Nat.leb 1 appR && Nat.leb appR 8)%bool.

  (* THE PROGRAM OF THE APPLICATION: its word core, as a WordIR program, given the two computed conditions *)
  Definition appProg (Hfit : appFitB = true) (Hports : appPortsB = true) : WProg :=
    mkWProg F (@dec F (finF a)) (compileForm a) (fun m => m = appX0) ansLoc (ansLen a) appArity (@enum F (finF a)) appR appX0 appLen appBound
      appAns_le (fun x => iff_refl _) appX0_Inv Hfit Hports.

  (* the core of the program is the word core of the application *)
End AppProg.
