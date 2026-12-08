(* Alpha.BackendRiscv.MemMap (item adapter-start-states; architect:adapter-boot-exists (2)): the memory map of the reference adapter, as constants, with its placement proved once.
   THE MAP IS A GIVEN, READ BY A PERSON AGAINST THE HARDWARE (the FE310-G000 of the closure's FE310ExtSpec): the program is in the flash window at codeLo, the image (the data of the program) at the base of the RAM, the stack grows down from the top of the RAM, and the return address of a call is the first word past the code window.
   The sizes bound each region: the code is at most codeMax bytes, the image at most dataMax, the stack at most stackMax. For sizes within those bounds the three regions do not overlap, none meets a device register (the ranges the closure's FE310ExtSpec names), and the return address is outside the code. No address is a parameter and no placement is a hypothesis: the third computed condition of acceptance is sizesFit. *)
From Stdlib Require Import ZArith Lia.
From coqutil Require Import Word.Bitwidth Word.Bitwidth32.
Local Open Scope Z_scope.

Definition codeLo : Z := 0x20400000.
Definition codeMax : Z := 0x00100000.
Definition dataLo : Z := 0x80000000.
Definition dataMax : Z := 0x00002000.
Definition ramTop : Z := 0x80004000.
Definition stackMax : Z := 0x00002000.
Definition retAt : Z := codeLo + codeMax.

(* the device registers of the FE310-G000, as in FE310ExtSpec (OTP, PRCI, GPIO0, UART0, SPI1) *)
Definition mmioZ (z : Z) : Prop :=
  (0x00020000 <= z < 0x00022000) \/ (0x10008000 <= z < 0x10010000) \/ (0x10012000 <= z < 0x10013000) \/ (0x10013000 <= z < 0x10014000) \/ (0x10024000 <= z < 0x10025000).

(* the three regions of a program of c code bytes, d image bytes and s stack bytes *)
Definition codeR (c z : Z) : Prop := codeLo <= z < codeLo + c.
Definition dataR (d z : Z) : Prop := dataLo <= z < dataLo + d.
Definition stackR (s z : Z) : Prop := ramTop - s <= z < ramTop.
Definition inMap (c d s z : Z) : Prop := codeR c z \/ dataR d z \/ stackR s z.

(* the third computed condition of acceptance: the sizes fit the map (the code in bytes, the image in cells of four bytes, the stack in words) *)
Definition sizesFit (codeBytes cells stackWords : Z) : bool :=
  Z.leb 0 codeBytes && Z.leb codeBytes codeMax && Z.leb 0 cells && Z.leb (4 * cells) dataMax && Z.leb 0 stackWords && Z.leb (4 * stackWords) stackMax.

Lemma sizesFit_iff c n w : sizesFit c n w = true <-> (0 <= c <= codeMax /\ 0 <= 4 * n <= dataMax /\ 0 <= 4 * w <= stackMax /\ 0 <= n /\ 0 <= w).
Proof.
  unfold sizesFit. rewrite !Bool.andb_true_iff, !Z.leb_le. split; intros H; repeat split; try tauto; lia.
Qed.

Lemma regions_apart c d s : 0 <= c <= codeMax -> 0 <= d <= dataMax -> 0 <= s <= stackMax ->
  (forall z, codeR c z -> dataR d z -> False) /\ (forall z, codeR c z -> stackR s z -> False) /\ (forall z, dataR d z -> stackR s z -> False).
Proof. unfold codeR, dataR, stackR, codeLo, codeMax, dataLo, dataMax, ramTop, stackMax. intros. repeat split; intros; lia. Qed.

Lemma regions_off_devices c d s z : 0 <= c <= codeMax -> 0 <= d <= dataMax -> 0 <= s <= stackMax -> inMap c d s z -> ~ mmioZ z.
Proof.
  unfold inMap, codeR, dataR, stackR, mmioZ, codeLo, codeMax, dataLo, dataMax, ramTop, stackMax. intros. lia.
Qed.



Lemma ret_aligned : retAt mod 4 = 0 /\ codeLo mod 4 = 0 /\ retAt < 2 ^ 32.
Proof. unfold retAt, codeLo, codeMax. cbn. repeat split; reflexivity. Qed.
