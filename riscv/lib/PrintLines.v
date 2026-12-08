(* Alpha gate helper (item p18-rule-nodes; python-glue probe, recommendation 2): the text of a gate printout, written by the compile as it is.
   A gate leaf computes a `list string` of finished lines and ends with
     Redirect "<name>" Definition <name>_printed : True := ltac2:(print_lines constr:(<lines>); exact I).
   so that `<name>.out` holds the lines, one per line, each ending in a newline, with nothing added: no quoting to undo and no filter
   (`Redirect` of `Eval` would print the list with its quotes, and `Ltac2 Eval` adds a line `- : unit = ()`).
   A module of the theory Alpha.BackendRiscv (ruling architect:printlines-module): a printer requires it with `From Alpha.BackendRiscv Require Import PrintLines.` and the reach reads it as a unit (its declarations are reached by the printers that read them, never by a Load of source). The lines are
   `string`s (Ascii); the join into one primitive string is computed by vm_compute: an evaluation, not a proof, like the lazy it replaced; the VM is already trusted by the kernel's conversion, then Ltac2 prints the string raw
   (Message.print adds the final newline, so the last line is not followed by one here). *)

From Corelib Require Import PrimString PrimInt63.
From Alpha.BackendRiscv Require Export PrintText.
From Ltac2 Require Import Ltac2 Message Constr Pstring.
Open Scope string_scope.

(* the lines of two sources, the finished lines (strings) and then lines already primitive strings, printed as one text *)
Ltac2 print_lines2 (l : constr) (m : constr) : unit :=
  let mv := Std.eval_vm None constr:(pjoinP $m) in
  match Constr.Unsafe.kind (Std.eval_vm None constr:(PrimString.cat (pjoinLines $l) (PrimString.cat (PrimString.make 1%uint63 10%uint63) $mv))) with
  | Constr.Unsafe.String p => Message.print (Message.of_string (Pstring.to_string p))
  | _ => Control.throw (Init.Tactic_failure (Some (Message.of_string "print_lines2: the lines did not reduce to a string")))
  end.

Ltac2 print_lines (l : constr) : unit :=
  match Constr.Unsafe.kind (Std.eval_vm None constr:(pjoinLines $l)) with
  | Constr.Unsafe.String p => Message.print (Message.of_string (Pstring.to_string p))
  | _ => Control.throw (Init.Tactic_failure (Some (Message.of_string "print_lines: the lines did not reduce to a string")))
  end.
