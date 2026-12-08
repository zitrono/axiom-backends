(* Alpha.BackendRiscv.Naming (item riscv-accepts-wordir; architect:riscv-accepts-wordir follow-up): the two facts about a WordIR program that no program has to supply, proved once.
   The locals of the compile are numbered bLoc n = 4n for a binder and ansLoc j = 4j + 1 for a cell of an answer, so each numbering is injective (the hypothesis wHin of Accept.WProg, and the locations of the answer's cells).
   The adapter names the function of an entry by the position of the entry in the list of the program's entries, in unary (Front.rep): distinct entries of a list without repetition have distinct names (the hypothesis wHnm). *)
From Stdlib Require Import List Arith Lia String.
Import ListNotations.
From Alpha.Arch Require Import AppCompile_units.AppCompile__Compile.
From Alpha.BackendRiscv Require Import Front.

Lemma bLoc_inj a b : bLoc a = bLoc b -> a = b. Proof. unfold bLoc. lia. Qed.

(* the name of an entry: its position in the list of entries *)
Definition entryName {X : Type} (dx : forall a b : X, {a = b} + {a <> b}) (es : list X) (x : X) : string := rep (posL dx es x).

Lemma posL_inj {X : Type} (dx : forall a b : X, {a = b} + {a <> b}) (es : list X) (x y : X) : In x es -> In y es -> posL dx es x = posL dx es y -> x = y.
Proof.
  induction es as [|z r IH]; intros Hx Hy H; [destruct Hx|]. cbn [posL] in H.
  destruct (dx x z) as [->|nx]; destruct (dx y z) as [->|ny].
  - reflexivity.
  - discriminate.
  - discriminate.
  - apply Nat.succ_inj in H. destruct Hx as [->|Hx]; [exfalso; apply nx; reflexivity|]. destruct Hy as [->|Hy]; [exfalso; apply ny; reflexivity|]. exact (IH Hx Hy H).
Qed.

Lemma NoDup_map_on {A B : Type} (f : A -> B) (l : list A) : (forall a b, In a l -> In b l -> f a = f b -> a = b) -> NoDup l -> NoDup (map f l).
Proof.
  intros Hf H. induction H as [|x l Hx Hl IH]; cbn [map]; [constructor|].
  constructor.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as (y & Hy & Hin). assert (y = x) by (apply Hf; [right; exact Hin|left; reflexivity|exact Hy]). subst y. exact (Hx Hin).
  - apply IH. intros a b Ha Hb E. apply Hf; [right; exact Ha|right; exact Hb|exact E].
Qed.

Lemma entryName_nodup {X : Type} (dx : forall a b : X, {a = b} + {a <> b}) (es : list X) : NoDup es -> NoDup (map (entryName dx es) es).
Proof.
  intros H. apply NoDup_map_on; [|exact H].
  intros x y Hx Hy E. apply rep_inj in E. exact (posL_inj dx es x y Hx Hy E).
Qed.
