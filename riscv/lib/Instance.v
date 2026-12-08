(* Alpha.BackendRiscv.Instance: the section hypothesis valid_frame of Fit.v holds of the concrete primitives of the closure, MetricMinimalMMIO (valid_machine reads the memory and the executable addresses only). *)
From Stdlib Require Import ZArith List.
From coqutil Require Import Map.Interface Word.Bitwidth.
From riscv.Spec Require Import Decode Primitives.
From riscv.Platform Require Import RiscvMachine MetricRiscvMachine MinimalMMIO MetricMinimalMMIO.
From riscv.Utility Require Import Utility.

Section Inst.
  Context {width: Z} {BW: Bitwidth width}.
  Context {Mem: map.map (bits width) byte} {Registers: map.map Register (bits width)} {mmio_spec: MMIOSpec}.

  Lemma mmio_valid_frame (t t' : MetricRiscvMachine) :
    getMem t' = getMem t -> getXAddrs t' = getXAddrs t ->
    Primitives.valid_machine (PrimitivesParams := MetricMinimalMMIOPrimitivesParams) t ->
    Primitives.valid_machine (PrimitivesParams := MetricMinimalMMIOPrimitivesParams) t'.
  Proof.
    intros Hm Hx. cbn [Primitives.valid_machine MetricMinimalMMIOPrimitivesParams]. rewrite Hm, Hx. exact (fun H => H).
  Qed.
End Inst.

(* the placement of the memory map (MemMap) against the device registers of the FE310: a machine whose memory lies in the three regions and whose executable addresses lie in the code is valid (the hypothesis valid_boot of Fit.v, proved) *)
From coqutil Require Import Word.Bitwidth32.
From riscv.Platform Require Import FE310ExtSpec.
From coqutil.Datatypes Require Import PropSet.
From Alpha.BackendRiscv Require Import MemMap Boot.
Section Boot32.
  Local Open Scope Z_scope.
  Context {Mem : map.map (bits 32) byte} {Mem_ok : map.ok Mem} {Registers : map.map Register (bits 32)}.

  Lemma fe310_mmio_Z (a : bits 32) : @isMMIOAddr 32 BW32 Mem (@FE310_mmio 32 BW32 Mem) a -> mmioZ (Zmod.unsigned a).
  Proof. cbn. unfold isOTP, isPRCI, isGPIO0, isUART0, isSPI1, mmioZ. tauto. Qed.

  Lemma mmio_valid_boot (t : MetricRiscvMachine) (c d s : Z) :
    0 <= c <= codeMax -> 0 <= d <= dataMax -> 0 <= s <= stackMax ->
    dom (inMap c d s) (getMem t) -> (forall a, List.In a (getXAddrs t) -> codeR c (Zmod.unsigned a)) ->
    Primitives.valid_machine (PrimitivesParams := @MetricMinimalMMIOPrimitivesParams 32 BW32 Mem Registers (@FE310_mmio 32 BW32 Mem)) t.
  Proof.
    intros Hc Hd Hs Hm Hx. cbn [Primitives.valid_machine MetricMinimalMMIOPrimitivesParams]. split.
    - intros k Hk. cbn. destruct (map.get (getMem t) k) as [v|] eqn:E; [|rewrite map.get_empty; exact E].
      exfalso. exact (regions_off_devices c d s _ Hc Hd Hs (Hm k v E) (fe310_mmio_Z k Hk)).
    - intros a. destruct (List.in_dec (fun x y : bits 32 => match Z.eq_dec (Zmod.unsigned x) (Zmod.unsigned y) with left e => left (Zmod.unsigned_inj _ _ _ e) | right n => right (fun h => n (f_equal Zmod.unsigned h)) end) a (getXAddrs t)) as [Ha|Ha].
      + right. intros Hmm. exact (regions_off_devices c d s _ Hc Hd Hs (or_introl (Hx a Ha)) (fe310_mmio_Z a Hmm)).
      + left. exact Ha.
  Qed.
End Boot32.
