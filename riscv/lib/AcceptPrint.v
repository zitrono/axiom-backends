(* The acceptance print (dune of this directory): for each application of the framework release, the entries of its generated list Alpha.AppsIndex.Index.applications (each the application at its own types, with its words, whose title names it here), whether the RISC-V Backend accepts its word core, and for a condition that fails the bound that failed, written by the compile into app_accept.out, one line each, space separated:
     <top> fits for any image and any arguments (L = M = 2^32 - 1) <bool> [first failing form <i> bound <n>]
     <top> ports <bool> largest arity <n> answer cells <n>
     <top> compiled <bool> valid <bool> instructions <n>
     <top> encodings <bool>
     <top> sizes <bool> code bytes <n> image cells <n> stack words <n>
     <top> accepted <bool>
   No application is named in this file: the list is the release's own, so an application the release gains is accepted or refused here with no edit. An application that does not fit is still an application: its line says false and breaks no build. *)
From Stdlib Require Import List Strings.String NArith ZArith.
Import ListNotations.
From Alpha.Arch Require Import AppSyntax_units.AppSyntax__Finite AppSyntax_units.AppSyntax__Syntax.
From Alpha.BackendRiscv Require Import Table PrintText PrintLines.
From Alpha.Arch Require Import AppReading_units.AppReading__Words AppReading_units.AppReading__Checked.
From Alpha.AppsIndex Require Import Index.
From Ltac2 Require Import Ltac2.
Open Scope string_scope.

Redirect "app_accept" Definition app_accept_out : True := ltac2:(print_lines constr:(
  let bS := fun (b : bool) => if b then "true" else "false" in
  let showN := fun (n : N) => Stdlib.Numbers.DecimalString.NilZero.string_of_uint (N.to_uint n) in
  let missS := fun (m : option (nat * N * N)) => match m with None => "" | Some (i, c, l) => " first failing form " ++ natS i ++ " bound " ++ showN (N.max c l) end in
  let acceptLines := fun (S F A Fo : Type) (name : string) (a : App S F A Fo) =>
    let f := Alpha.BackendRiscv.Table.facts a in
    [ name ++ " fits for any image and any arguments (L = M = 2^32 - 1) " ++ bS (Alpha.BackendRiscv.Table.afFit f) ++ missS (Alpha.BackendRiscv.Table.afMiss f);
      name ++ " ports " ++ bS (Alpha.BackendRiscv.Table.afPorts f) ++ " largest arity " ++ natS (Alpha.BackendRiscv.Table.afArity f) ++ " answer cells " ++ natS (Alpha.BackendRiscv.Table.afCells f);
      name ++ " compiled " ++ bS (Alpha.BackendRiscv.Table.afCompiled f) ++ " valid " ++ bS (Alpha.BackendRiscv.Table.afValid f) ++ " instructions " ++ natS (Alpha.BackendRiscv.Table.afInstrs f);
      name ++ " encodings " ++ bS (Alpha.BackendRiscv.Table.afEnc f);
      name ++ " sizes " ++ bS (Alpha.BackendRiscv.Table.afSz f) ++ " code bytes " ++ natS (Z.to_nat (Alpha.BackendRiscv.Table.afCode f)) ++ " image cells " ++ natS (Alpha.BackendRiscv.Table.afImg f) ++ " stack words " ++ natS (Z.to_nat (Alpha.BackendRiscv.Table.afStack f));
      name ++ " accepted " ++ bS (Alpha.BackendRiscv.Table.accepted a) ] in
  List.concat (List.map (fun e => acceptLines _ _ _ _ (xTitle (wLex (wData (eWords e)))) (eApp e)) Alpha.AppsIndex.Index.applications)); exact I).
