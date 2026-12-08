(* Alpha.BackendRiscv.PrintText (ruling architect:printlines-module): the Gallina helpers of a printout (the text of finished lines as primitive strings). Split from PrintLines because the glob attributes a reference by position to the declaration before it, so the Ltac2 of PrintLines is a unit of no declaration: its reads are the references of no declaration that the printers reach through the Require edge. A printer requires PrintLines, which exports this module. *)

From Corelib Require Import PrimString PrimInt63.
From Stdlib Require Import Strings.String Strings.Ascii Lists.List Arith.PeanoNat.
Import ListNotations.
Open Scope string_scope.

Fixpoint joinS (s : string) (l : list string) : string :=
  match l with [] => "" | [x] => x | x :: r => x ++ s ++ joinS s r end.

Definition natS (n : nat) : string :=
  let d := ["0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9"] in
  (fix go (fuel n : nat) : string :=
     match fuel with O => "" | S f => (if Nat.ltb n 10 then "" else go f (Nat.div n 10)) ++ nth (Nat.modulo n 10) d "" end) 4 n.

Definition bitI (b : bool) : PrimInt63.int := if b then 1%uint63 else 0%uint63.
Definition byteCode (a : ascii) : PrimInt63.int :=
  let '(Ascii b0 b1 b2 b3 b4 b5 b6 b7) := a in
  let sh (acc : PrimInt63.int) (b : bool) := PrimInt63.lor (PrimInt63.lsl acc 1%uint63) (bitI b) in
  sh (sh (sh (sh (sh (sh (sh (bitI b7) b6) b5) b4) b3) b2) b1) b0.
(* pstr: 64-character chunks (a left fold of one-character cats, at most 64 long), joined by a right fold: a right fold of one-character cats over about 114 KB is quadratic *)
Fixpoint pchunk (k : nat) (s : string) (acc : PrimString.string) : PrimString.string * string :=
  match k, s with
  | S k', String a r => pchunk k' r (PrimString.cat acc (PrimString.make 1%uint63 (byteCode a)))
  | _, _ => (acc, s)
  end.
Fixpoint pchunks (fuel : nat) (s : string) : list PrimString.string :=
  match fuel, s with
  | S f, String _ _ => let '(c, r) := pchunk 64 s (PrimString.make 0%uint63 0%uint63) in c :: pchunks f r
  | _, _ => []
  end.
Fixpoint pcatl (l : list PrimString.string) : PrimString.string :=
  match l with
  | [] => PrimString.make 0%uint63 0%uint63
  | x :: r => PrimString.cat x (pcatl r)
  end.
Definition pstr (s : string) : PrimString.string := pcatl (pchunks (String.length s) s).
Fixpoint pjoinLines (l : list string) : PrimString.string :=
  match l with
  | [] => PrimString.make 0%uint63 0%uint63
  | [x] => pstr x
  | x :: r => PrimString.cat (pstr x) (PrimString.cat (PrimString.make 1%uint63 10%uint63) (pjoinLines r))
  end.

Fixpoint pjoinP (l : list PrimString.string) : PrimString.string :=
  match l with
  | [] => PrimString.make 0%uint63 0%uint63
  | [x] => x
  | x :: r => PrimString.cat x (PrimString.cat (PrimString.make 1%uint63 10%uint63) (pjoinP r))
  end.
