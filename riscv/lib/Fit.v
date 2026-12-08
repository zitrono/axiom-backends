(* Alpha.BackendRiscv.Fit: compiler.Pipeline.compiler_correct as a Backend.Lowering (item f-bedrock2-prep; built by the g-backend-record-2 lane in a scratch copy of this project, research/alpha/base-law/arch/RESULT-g-backend-record-2.md, adapted: the Print Assumptions
   are in Assumptions.v and the instance bedrock2Backend is added). The source core is a call of a function of the compiled program (state: leakage, trace, memory, metrics, last results; request: function name and arguments; step: safe for every stack
   choice, with the postcondition on its results); the target core is the RISC-V machine (the step is mcomp_sat of run1, no cost); lPre is the machine set up for the call, lRel the machine back at the caller;
   The contract carries no cost (owner:contract-without-cost). The proof is conv1, conv2 (runsTo of the closure to Inev of the record) and the closure's own compiler_simulation; nothing of the compiler is proved here. *)
From Stdlib Require Import List ZArith String Arith Lia.
Import ListNotations.
From coqutil Require Import Map.Interface Word.Bitwidth Word.Bitwidth32.
From riscv.Spec Require Import Decode Machine Primitives MetricPrimitives.
From riscv.Platform Require Import Run RiscvMachine MetricRiscvMachine.
From riscv.Utility Require Import Utility Monads.
From bedrock2 Require Import MetricLeakageSemantics LeakageSemantics Semantics.
From compiler Require Import GoFlatToRiscv Pipeline LowerPipeline FlatToRiscvCommon FlatToRiscvFunctions MetricsToRiscv Spilling.
Require bedrock2.MetricLogging riscv.Platform.MetricLogging.
From Alpha.BackendRiscv Require Import Ab.
From compiler Require Import Registers regs_initialized.
From riscv.Utility Require Import RegisterNames.
Require Import riscv.Platform.MetricSane.
From Alpha.Arch Require Import AppToMachine_units.AppToMachine__Refine.
From Alpha.BackendRiscv Require Import Compiler.
From riscv.Utility Require Import bverify.
Require Import bedrock2.footpr.
Require coqutil.Datatypes.PropSet.
Require coqutil.Map.Separation.
From Alpha.BackendRiscv Require Import MemMap Boot.

Section Fit.
  (* the adapter is the 32-bit machine of the memory map (MemMap); the addresses are its constants *)
  Local Notation width := 32%Z.
  Local Notation BW := BW32.
  (* cbn must not compute 2^32 inside the type bits 32 of the words: the old proofs match on the unreduced type *)
  Local Opaque Z.pow.
  Local Notation word := (bits width).
  Context {mem : map.map word byte}
          {string_keyed_map : forall T : Type, map.map string T}
          {ext_spec : LeakageSemantics.ExtSpec}
          {mem_ok : map.ok mem}
          {string_keyed_map_ok : forall T : Type, map.ok (string_keyed_map T)}
          {ext_spec_ok : LeakageSemantics.ext_spec.ok ext_spec}
          {Registers : map.map Z word}
          {M : Type -> Type} {MM : Monad M} {RVM : RiscvProgramWithLeakage M word}
          {PRParams : PrimitivesParams M MetricRiscvMachine}
          {Registers_ok : map.ok Registers}
          {PR : MetricPrimitives PRParams}
          {iset : InstructionSet} {BWM : bitwidth_iset width iset}
          (compile_ext_call : string_keyed_map Z -> Z -> Z -> FlatImp.stmt Z -> list Instruction)
          (leak_ext_call : word -> string_keyed_map Z -> Z -> Z -> FlatImp.stmt Z -> list word -> list LeakageOfInstr.LeakageEvent)
          (cec : forall resvars extcall argvars, compiles_FlatToRiscv_correctly compile_ext_call leak_ext_call compile_ext_call (FlatImp.SInteract resvars extcall argvars))
          (cel : forall stackoffset posmap1 posmap2 c pos1 pos2,
                 List.length (compile_ext_call posmap1 pos1 stackoffset c) = List.length (compile_ext_call posmap2 pos2 stackoffset c)).
  Context (functions : list (string * (list string * list string * Syntax.cmd.cmd)))
          (instrs : list Instruction) (finfo : list (string * Z)) (req_stack_size : Z)
          (Hvalid : Pipeline.valid_src_funs functions = true)
          (Hcomp : Pipeline.compile compile_ext_call functions = Result.Success (instrs, finfo, req_stack_size)).
  Local Notation p_funcs := codeBase.
  Local Notation stack_hi := ramTopW.
  Local Notation ret_addr := retAddr.
  (* the initial image of the program, a list of words (its layout is imageAt of Boot), and the two computed conditions of acceptance beside the fit: every instruction of the compiled program is a valid encoding, and the sizes fit the memory map (MemMap.sizesFit) *)
  Context (img : list word)
          (Hbv : bvalidInstructions iset instrs = true)
          (Hsz : sizesFit (4 * Z.of_nat (length instrs)) (Z.of_nat (length img)) req_stack_size = true).
  (* a property of the primitives, as valid_frame below: a machine whose memory lies in the three regions and whose executable addresses lie in the code is valid (true of MetricMinimalMMIO with the FE310 device registers, since the regions avoid them: MemMap.regions_off_devices) *)
  Context (valid_boot : forall (t : MetricRiscvMachine) (c d s : Z), 0 <= c <= codeMax -> 0 <= d <= dataMax -> 0 <= s <= stackMax ->
             dom (inMap c d s) (getMem t) -> (forall a, List.In a (getXAddrs t) -> codeR c (Zmod.unsigned a)) -> valid_machine t).

  Record SState : Type := mkSS { sk : LeakageSemantics.leakage; st : Semantics.trace; sm : map.rep (map := mem); smc : bedrock2.MetricLogging.MetricLog; sret : list word }.
  Definition SReq : Type := (string * list word)%type.

  Local Notation regsOf t := (getRegs (getMachine t)).
  Local Notation logOf t := (getLog (getMachine t)).
  Local Notation pcOf t := (getPc (getMachine t)).

  (* the machine set up to serve the call q from the source state s *)
  Definition lPreD (q : SReq) (s : SState) (t : MetricRiscvMachine) : Prop :=
    exists f_rel_pos stack_lo Rdata Rexec kL,
      map.get (map.of_list finfo) (fst q) = Some f_rel_pos /\
      (req_stack_size <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word)%Z /\
      (Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word)%Z = 0%Z /\
      pcOf t = Zmod.add p_funcs (bits.of_Z width f_rel_pos) /\
      pcOf t <> ret_addr /\
      map.get (regsOf t) RegisterNames.ra = Some ret_addr /\
      (Zmod.unsigned ret_addr mod 4)%Z = 0%Z /\
      arg_regs_contain (regsOf t) (snd q) /\
      logOf t = st s /\
      getTrace (getMachine t) = Some kL /\
      machine_ok p_funcs stack_lo stack_hi instrs (sm s) Rdata Rexec t.

  (* the machine back at the caller after the call, between calls *)
  Definition lRelD (s : SState) (t : MetricRiscvMachine) : Prop :=
    exists stack_lo Rdata Rexec,
      (req_stack_size <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word)%Z /\
      (Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word)%Z = 0%Z /\
      arg_regs_contain (regsOf t) (sret s) /\
      logOf t = st s /\
      pcOf t = ret_addr /\
      machine_ok p_funcs stack_lo stack_hi instrs (sm s) Rdata Rexec t.

  (* the source: a call of a function, safe for every stack choice, with at most eight arguments *)
  Definition srcSafe (s : SState) (q : SReq) (Post : SState -> list word -> Prop) : Prop :=
    (length (snd q) <= 8)%nat /\
    exists argnames retnames fbody l,
      map.get (map := Semantics.env) (map.of_list (map := Semantics.env) functions) (fst q) = Some (argnames, retnames, fbody) /\
      map.of_list_zip argnames (snd q) = Some l /\
      forall pick_sp : LeakageSemantics.PickSp,
        MetricLeakageSemantics.exec.exec (pick_sp := pick_sp) (map.of_list (map := Semantics.env) functions) fbody (sk s) (st s) (sm s) l
          (Spilling.cost_spill_spec (smc s))
          (fun kH' t' m' l' mc' => exists retvals, map.getmany_of_list l' retnames = Some retvals /\
             Post (mkSS kH' t' m' mc' retvals) retvals).

  Lemma srcSafe_mono s q (P Q : SState -> list word -> Prop) : srcSafe s q P -> (forall s' r, P s' r -> Q s' r) -> srcSafe s q Q.
  Proof.
    intros Hs M'. destruct Hs as (Hl & argnames & retnames & fbody & l & G & Hz & Hr). split; [exact Hl|].
    exists argnames, retnames, fbody, l. split; [exact G|]. split; [exact Hz|].
    intros pick_sp. eapply MetricLeakageSemantics.exec.weaken; [exact (Hr pick_sp)|].
    cbv beta. intros k' t' m' l' mc' Hq. destruct Hq as (rv & E & Hp). exists rv. split; [exact E | apply M'; exact Hp].
  Qed.

  (* THE STARTS (architect:starts-have-content). A source start is the state of a program before its first call: no leakage, no trace, no cost, no returned words, and the memory holds the image by the layout and nothing else. No relation to the machine is in it. *)
  Definition srcInit (s : SState) : Prop :=
    sk s = nil /\ st s = nil /\ smc s = bedrock2.MetricLogging.EmptyMetricLog /\ sret s = nil /\ imageAt img (sm s).

  Definition srcCore : Core :=
    mkCore SState srcInit SReq (fun _ => list word) srcSafe srcSafe_mono.

  (* the reply of a target step: the words of the eight argument registers of the machine after the step (the registers the returned words are read back from; an absent register reads 0) *)
  Definition regVals (t : MetricRiscvMachine) : list word :=
    List.map (fun r => match map.get (regsOf t) r with Some v => v | None => bits.of_Z width 0 end) (reg_class.all reg_class.arg).
  (* the number of words function q returns *)
  Definition nret (q : SReq) : nat :=
    match map.get (map := Semantics.env) (map.of_list (map := Semantics.env) functions) (fst q) with Some (_, rets, _) => List.length rets | None => 0%nat end.

  Definition tgtStep (t : MetricRiscvMachine) (_ : unit) (Q : MetricRiscvMachine -> list word -> Prop) : Prop :=
    GoFlatToRiscv.mcomp_sat (run1 iset) t (fun t' => Q t' (regVals t')).

  Lemma tgtStep_mono t q (P Q : MetricRiscvMachine -> list word -> Prop) : tgtStep t q P -> (forall s' r, P s' r -> Q s' r) -> tgtStep t q Q.
  Proof. intros Hs M'. unfold tgtStep. eapply GoFlatToRiscv.mcomp_sat_weaken; [|exact Hs]. intros m Hm. apply M'. exact Hm. Qed.

  (* a target start is what the adapter states a boot of the loaded program gives (the adapter's reading of its boundary, read by a person): the machine of the closure's machine_ok with the program at the code base, the stack below the top of the RAM, the image where imageAt puts it, the stack pointer at the top, no log, the metrics at zero, and the program counter at the return address *)
  Definition stackLoW : word := stackLo (4 * req_stack_size).
  Definition tgtInit (t : MetricRiscvMachine) : Prop :=
    exists mH, imageAt img mH /\ machine_ok p_funcs stackLoW stack_hi instrs mH (Separation.emp True) (Separation.emp True) t /\
      pcOf t = ret_addr /\ logOf t = nil /\ getMetrics t = riscv.Platform.MetricLogging.EmptyMetricLog.

  Definition tgtCore : Core :=
    mkCore MetricRiscvMachine tgtInit unit (fun _ => list word) tgtStep tgtStep_mono.


  Lemma conv1 (Pf : MetricRiscvMachine -> Prop) (P' : MetricRiscvMachine -> list word -> Prop)
    (Hpf : forall f, Pf f -> P' f (regVals f)) :
    forall t1, FlatToRiscvCommon.runsTo t1 Pf ->
      RunsTo (runStep tgtCore tt) (fun a => match a with (t', Some r) => P' t' r | _ => False end) (t1, Some (regVals t1)).
  Proof.
    intros t1 H. unfold FlatToRiscvCommon.runsTo in H.
    induction H.
    - apply RunsDone. cbn. apply Hpf. assumption.
    - eapply RunsStep with (mid := fun a => exists t', a = (t', Some (regVals t')) /\ midset t').
      + cbn. unfold tgtStep. eapply GoFlatToRiscv.mcomp_sat_weaken; [|exact H]. intros m Hm. exists m. split; [reflexivity | exact Hm].
      + intros a Ha. destruct Ha as (t' & -> & Ht'). exact (H1 t' Ht' Hpf).
  Qed.

  Lemma conv2 (Pf : MetricRiscvMachine -> Prop) (P' : MetricRiscvMachine -> list word -> Prop)
    (Hpf : forall f, Pf f -> P' f (regVals f)) (t0 : MetricRiscvMachine) :
    FlatToRiscvCommon.runsTo t0 Pf -> ~ Pf t0 -> Inev tgtCore tt P' t0.
  Proof.
    intros H Hn. unfold FlatToRiscvCommon.runsTo in H. unfold Inev.
    destruct H as [HP | midset Hs Hm].
    - exfalso. exact (Hn HP).
    - eapply RunsStep with (mid := fun a => exists t', a = (t', Some (regVals t')) /\ midset t').
      + cbn. unfold tgtStep. eapply GoFlatToRiscv.mcomp_sat_weaken; [|exact Hs]. intros m Hm'. exists m. split; [reflexivity | exact Hm'].
      + intros a Ha. destruct Ha as (t' & -> & Ht'). exact (conv1 Pf P' Hpf t' (Hm t' Ht')).
  Qed.

  (* the returned words read back from the registers *)

  Lemma getmany_map (m : Registers) (ks : list Z) (vs : list word) : map.getmany_of_list m ks = Some vs ->
    List.map (fun r => match map.get m r with Some v => v | None => bits.of_Z width 0 end) ks = vs.
  Proof.
    revert vs. induction ks as [|k ks IH]; intros vs H; unfold map.getmany_of_list in H; cbn in H.
    - injection H as <-. reflexivity.
    - destruct (map.get m k) as [v|] eqn:Ek; [|discriminate]. destruct (List.option_all (List.map (map.get m) ks)) as [r|] eqn:E; [|discriminate].
      injection H as <-. cbn. rewrite Ek. f_equal. apply IH. unfold map.getmany_of_list. exact E.
  Qed.

  Lemma getmany_strings (m : map.rep (map := string_keyed_map word)) (ks : list string) (vs : list word) : map.getmany_of_list m ks = Some vs -> length vs = length ks.
  Proof.
    revert vs. induction ks as [|k ks IH]; intros vs H; unfold map.getmany_of_list in H; cbn in H.
    - injection H as <-. reflexivity.
    - destruct (map.get m k) as [v|]; [|discriminate]. destruct (List.option_all (List.map (map.get m) ks)) as [r|] eqn:E; [|discriminate].
      injection H as <-. cbn. f_equal. apply IH. unfold map.getmany_of_list. exact E.
  Qed.

  Lemma regVals_firstn (t : MetricRiscvMachine) (rv : list word) : arg_regs_contain (regsOf t) rv -> List.firstn (length rv) (regVals t) = rv.
  Proof.
    intros H. unfold regVals. rewrite List.firstn_map. exact (getmany_map _ _ _ H).
  Qed.

  Lemma fwd_ok (s : SState) (t : MetricRiscvMachine) (q : SReq) (Hp : lPreD q s t) (Post : SState -> list word -> Prop) (Hs : srcSafe s q Post) :
    Inev tgtCore tt (fun t' r' => exists s', Post s' (List.firstn (nret q) r') /\ lRelD s' t') t.
  Proof.
    destruct Hp as (f_rel_pos & stack_lo & Rdata & Rexec & kL & Hf & Hs1 & Hs2 & Hpc & Hpc' & Hra & Hrm & Hargs & Hlog & Htr & Hmok).
    destruct q as [fname argvals]. cbn in *.
    pose proof (compiler_simulation width BW mem string_keyed_map ext_spec mem_ok string_keyed_map_ok ext_spec_ok Registers M MM RVM PRParams Registers_ok PR iset BWM compile_ext_call leak_ext_call cec cel functions instrs finfo req_stack_size fname p_funcs stack_hi ret_addr Hvalid Hcomp (sk s) kL) as C.
    destruct C as (f & pick_sp & C).
    destruct Hs as (Hl8 & argnames & retnames & fbody & l & G & Hz & Hex).
    specialize (C (st s) (sm s) argvals (smc s) (fun kH' t' m' rv mc' => length rv = nret (fname, argvals) /\ Post (mkSS kH' t' m' mc' rv) rv)).
    assert (Prem : exists (argnames retnames : list string) (fbody : Syntax.cmd.cmd) (l : string_keyed_map word),
      map.get (map := Semantics.env) (map.of_list (map := Semantics.env) functions) fname = Some (argnames, retnames, fbody) /\
      map.of_list_zip argnames argvals = Some l /\
      MetricLeakageSemantics.exec (pick_sp := pick_sp) (map.of_list (map := Semantics.env) functions) fbody (sk s) (st s) (sm s) l (cost_spill_spec (smc s))
        (fun kH' t' m' l' mc' => exists retvals, map.getmany_of_list l' retnames = Some retvals /\ (length retvals = nret (fname, argvals) /\ Post (mkSS kH' t' m' mc' retvals) retvals))).
    { exists argnames, retnames, fbody, l. split; [exact G|]. split; [exact Hz|].
      eapply MetricLeakageSemantics.exec.weaken; [exact (Hex pick_sp)|].
      cbv beta. intros k' t' m' l' mc' (rv & E & Hp). exists rv. split; [exact E|]. split; [|exact Hp].
      unfold nret. cbn [fst] in *. rewrite G. cbn. exact (getmany_strings _ _ _ E). }
    destruct (C Prem (raiseMetrics (cost_compile_spec (getMetrics t)))) as (f_rel_pos' & Hf' & C2).
    rewrite Hf in Hf'. injection Hf' as Hf'. subst f_rel_pos'.
    specialize (C2 t stack_lo Rdata Rexec Hs1 Hs2 Hpc Hra Hrm Hargs Hlog Htr eq_refl Hmok).
    refine (conv2 _ _ ?[hp] t C2 ?[hn]).
    [hn]: { intros HP. destruct HP as (kH' & mH' & rv & _ & _ & _ & _ & Hpc2 & _). exact (Hpc' Hpc2). }
    [hp]: { intros final Hfin. destruct Hfin as (kH' & mH' & rv & Hret & (mcH' & Hle & Hpost) & Htrace & Hdiff & Hpc2 & Hm2).
    destruct Hpost as (Hlen & Hpost). exists (mkSS kH' (getLog (getMachine final)) mH' mcH' rv). split.
    - rewrite <- Hlen. rewrite (regVals_firstn _ _ Hret). exact Hpost.
    - exact (ex_intro _ stack_lo (ex_intro _ Rdata (ex_intro _ Rexec (conj Hs1 (conj Hs2 (conj Hret (conj eq_refl (conj Hpc2 Hm2)))))))). }
  Qed.

  (* ================= the boot (architect:adapter-boot-exists): the starts are proved related, not unfolded ================= *)
  Lemma sizes_ok : (0 <= 4 * Z.of_nat (length instrs) <= codeMax /\ 0 <= 4 * Z.of_nat (length img) <= dataMax /\ 0 <= 4 * req_stack_size <= stackMax)%Z.
  Proof using Hsz. apply sizesFit_iff in Hsz. lia. Qed.

  Lemma stack_arith : Zmod.unsigned (Zmod.sub stack_hi stackLoW) = (4 * req_stack_size)%Z.
  Proof using Hsz.
    destruct sizes_ok as (_ & _ & Hst). unfold stackLoW. rewrite bits.unsigned_sub, unsigned_ramTopW, unsigned_stackLo by exact Hst.
    replace (ramTop - (ramTop - 4 * req_stack_size))%Z with (4 * req_stack_size)%Z by lia. apply Z.mod_small. unfold stackMax in Hst. rewrite p32. lia.
  Qed.

  Lemma stack_cond : (req_stack_size <= Zmod.unsigned (Zmod.sub stack_hi stackLoW) / SeparationLogic.bytes_per_word)%Z /\ (Zmod.unsigned (Zmod.sub stack_hi stackLoW) mod SeparationLogic.bytes_per_word)%Z = 0%Z.
  Proof using Hsz.
    assert (E : SeparationLogic.bytes_per_word (width := 32) = 4%Z) by (vm_compute; reflexivity).
    rewrite stack_arith, E. split; [rewrite Z.mul_comm, Z.div_mul by lia; lia|]. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.

  Lemma fold_put_regs (v : word) (ks : list Z) : forall (m0 : Registers) k, (List.In k ks \/ map.get m0 k = Some v) -> map.get (List.fold_left (fun r k => map.put r k v) ks m0) k = Some v.
  Proof.
    induction ks as [|a ks IH]; intros m0 k H; cbn [List.fold_left].
    - destruct H as [Hn|H]; [destruct Hn|exact H].
    - apply IH. destruct H as [Hn|H]; [destruct Hn as [->|Hn]; [right; apply map.get_put_same|left; exact Hn]|].
      right. rewrite map.get_put_dec. destruct (Z.eqb_spec a k); [reflexivity|exact H].
  Qed.

  Lemma regs_exist (v : word) : exists r : Registers, regs_initialized r /\ map.get r RegisterNames.sp = Some v.
  Proof.
    exists (List.fold_left (fun r k => map.put r k v) (List.map Z.of_nat (seq 1 31)) map.empty). split.
    - intros k Hk. exists v. apply fold_put_regs. left. apply in_map_iff. exists (Z.to_nat k). split; [lia|]. apply in_seq. lia.
    - apply fold_put_regs. left. vm_compute. tauto.
  Qed.

  Definition xaddrsOf : list word := List.map (fun i => Zmod.add codeBase (bits.of_Z 32 (Z.of_nat i))) (seq 0 (Z.to_nat (4 * Z.of_nat (length instrs)))).

  Lemma xaddrs_iff (a : word) : (0 <= 4 * Z.of_nat (length instrs) <= codeMax)%Z -> (List.In a xaddrsOf <-> codeR (4 * Z.of_nat (length instrs)) (Zmod.unsigned a)).
  Proof.
    intros Hc. unfold xaddrsOf. rewrite in_map_iff. split.
    - intros (i & <- & Hi). apply in_seq in Hi.
      assert (Hz : (Z.of_nat i < 4 * Z.of_nat (length instrs))%Z) by (destruct Hi as [_ Hi]; cbn [Nat.add] in Hi; apply Nat2Z.inj_lt in Hi; rewrite Z2Nat.id in Hi by lia; exact Hi).
      pose proof (Nat2Z.is_nonneg i). rewrite bits.unsigned_add, bits.unsigned_of_Z, unsigned_codeBase. unfold codeR, codeLo, codeMax in *. rewrite p32.
      rewrite (Z.mod_small (Z.of_nat i)) by lia. rewrite Z.mod_small by lia. lia.
    - intros Hz. unfold codeR in Hz. rewrite <- unsigned_codeBase in Hz. pose proof (bits.unsigned_range a ltac:(lia)) as Ra.
      exists (Z.to_nat (Zmod.unsigned a - Zmod.unsigned codeBase)). split.
      + apply Zmod.unsigned_inj. rewrite bits.unsigned_add, bits.unsigned_of_Z, Z2Nat.id by lia.
        pose proof (bits.unsigned_range codeBase ltac:(lia)) as Rb. rewrite (Z.mod_small (Zmod.unsigned a - Zmod.unsigned codeBase)) by lia.
        replace (Zmod.unsigned codeBase + (Zmod.unsigned a - Zmod.unsigned codeBase))%Z with (Zmod.unsigned a) by lia. apply Z.mod_small. lia.
      + apply in_seq. split; [lia|]. cbn [Nat.add]. apply Z2Nat.inj_lt; lia.
  Qed.

  Lemma boot_exists (s : SState) : srcInit s -> exists t, tgtInit t /\ lRelD s t.
  Proof using All.
    intros (Hk & Ht & Hm & Hr & HI). destruct sizes_ok as (Hc & Hd & Hst).
    pose proof (bvalidInstructions_valid iset instrs Hbv) as V.
    destruct (bootMem_exists iset instrs img req_stack_size (sm s) V Hst Hd Hc HI) as (m & Msep & Mdom & mc & Pc & Dc).
    destruct (regs_exist stack_hi) as (r & Ri & Rs).
    set (t := mkMetricRiscvMachine (mkRiscvMachine r ret_addr (Zmod.add ret_addr (bits.of_Z 32 4)) m xaddrsOf nil (Some nil)) riscv.Platform.MetricLogging.EmptyMetricLog).
    assert (Hmo : machine_ok p_funcs stackLoW stack_hi instrs (sm s) (Separation.emp True) (Separation.emp True) t).
    { unfold machine_ok. refine (conj Msep (conj _ (conj _ (conj eq_refl (conj Ri (conj Rs _)))))).
      - unfold PropSet.subset, PropSet.of_list, PropSet.elem_of. intros a Ha. cbn [getXAddrs getMachine t].
        apply (proj2 (xaddrs_iff a Hc)). unfold footpr, footprint_underapprox in Ha.
        destruct (Ha mc (with_emp_True _ mc Pc)) as (v & Hv). exact (Dc a v Hv).
      - cbn [getPc getMachine t]. unfold retAddr. rewrite bits.unsigned_of_Z_small by (unfold retAt, codeLo, codeMax; rewrite p32; lia). exact (proj1 (ret_aligned)).
      - cbn [getMachine t]. apply (valid_boot t (4 * Z.of_nat (length instrs)) (4 * Z.of_nat (length img)) (4 * req_stack_size)); [exact Hc|exact Hd|exact Hst|exact Mdom|].
        cbn [getXAddrs getMachine t]. intros a Ha. exact (proj1 (xaddrs_iff a Hc) Ha). }
    exists t. split.
    - exists (sm s). split; [exact HI|]. refine (conj Hmo (conj eq_refl (conj eq_refl eq_refl))).
    - exists stackLoW, (Separation.emp True), (Separation.emp True). destruct stack_cond as (S1 & S2).
      refine (conj S1 (conj S2 (conj _ (conj _ (conj eq_refl Hmo))))).
      + unfold arg_regs_contain. rewrite Hr. reflexivity.
      + cbn [logOf getLog getMachine t]. rewrite Ht. reflexivity.
  Qed.

  Lemma boot_back (t : MetricRiscvMachine) : tgtInit t -> exists s, srcInit s /\ lRelD s t.
  Proof using Hsz.
    intros (mH & HI & Hmo & Hpc & Hlog & Hmet).
    exists (mkSS nil nil mH bedrock2.MetricLogging.EmptyMetricLog nil). split.
    - cbn. repeat split. exact HI.
    - exists stackLoW, (Separation.emp True), (Separation.emp True). destruct stack_cond as (S1 & S2).
      refine (conj S1 (conj S2 (conj _ (conj _ (conj Hpc Hmo))))).
      + unfold arg_regs_contain. reflexivity.
      + cbn [st]. exact Hlog.
  Qed.

  Definition fitLowering : Lowering srcCore tgtCore.
  Proof.
    refine (mkLowering srcCore tgtCore (fun _ => tt) (fun q r => List.firstn (nret q) r) lPreD lRelD _ _ _).
    - intros s Hs. exact (boot_exists s Hs).
    - intros t Ht. exact (boot_back t Ht).
    - intros s t q Hp Post Hs. exact (fwd_ok s t q Hp Post Hs).
  Defined.


  (* ================= the loader (architect:backend-availability) ================= *)
  Local Notation argRegs n := (List.firstn n (reg_class.all reg_class.arg)).
  Definition entryOf (pos : Z) : word := Zmod.add p_funcs (bits.of_Z width pos).

  (* the requests the machine can take: at most eight arguments, a function of the program, its entry and the return address word-aligned, the entry not the return address.
     The alignments are in the loader because compiler_correct does not state that finfo is 4-aligned (named mismatch M1). *)
  Definition ldFitsD (q : SReq) : Prop :=
    (length (snd q) <= 8)%nat /\ (Zmod.unsigned ret_addr mod 4)%Z = 0%Z /\
    exists pos, map.get (map.of_list finfo) (fst q) = Some pos /\ (Zmod.unsigned (entryOf pos) mod 4)%Z = 0%Z /\ entryOf pos <> ret_addr.

  (* setting a request up: pc at the function's entry, ra the return address, the arguments in the argument registers, sp, memory, executable addresses, log and metrics as they were, the leak trace restarted *)
  Definition ldLoadD (q : SReq) (t t' : MetricRiscvMachine) : Prop :=
    exists pos, map.get (map.of_list finfo) (fst q) = Some pos /\
      pcOf t' = entryOf pos /\ getNextPc (getMachine t') = Zmod.add (entryOf pos) (bits.of_Z width 4) /\
      getMem t' = getMem t /\ getXAddrs t' = getXAddrs t /\ logOf t' = logOf t /\ getMetrics t' = getMetrics t /\
      getTrace (getMachine t') = Some nil /\
      map.get (regsOf t') ra = Some ret_addr /\ arg_regs_contain (regsOf t') (snd q) /\
      map.get (regsOf t') sp = map.get (regsOf t) sp /\ (regs_initialized (regsOf t) -> regs_initialized (regsOf t')).

  (* the one property of the primitives the loader needs: valid_machine reads memory and executable addresses only (true of MetricMinimalMMIO: undef_on mem isMMIOAddr, disjoint xaddrs isMMIOAddr; a section hypothesis, since valid_machine is abstract in PrimitivesParams) *)
  Hypothesis valid_frame : forall t t' : MetricRiscvMachine, getMem t' = getMem t -> getXAddrs t' = getXAddrs t -> valid_machine t -> valid_machine t'.

  Lemma put_args (names : list Z) (vals : list word) (m : Registers) :
    NoDup names -> length names = length vals ->
    exists m', map.putmany_of_list_zip names vals m = Some m' /\ map.getmany_of_list m' names = Some vals /\
               forall k, ~ In k names -> map.get m' k = map.get m k.
  Proof.
    revert vals m. induction names as [|k ks IH]; intros [|v vs] m Hnd Hl; try discriminate Hl.
    - exists m. cbn. repeat split; reflexivity.
    - cbn in Hl. apply Nat.succ_inj in Hl. inversion Hnd as [|? ? Hk Hnd']; subst.
      destruct (IH vs (map.put m k v) Hnd' Hl) as (m' & E & G & F).
      exists m'. split; [cbn; exact E|]. split.
      + assert (map.get m' k = Some v) as Gk.
        { rewrite (F k Hk). apply map.get_put_same. }
        unfold map.getmany_of_list in G |- *. cbn [List.map List.option_all]. rewrite Gk, G. reflexivity.
      + intros k0 Hk0. rewrite (F k0 (fun H => Hk0 (or_intror H))).
        rewrite map.get_put_dec. destruct (Z.eqb_spec k k0) as [->|n]; [exfalso; apply Hk0; left; reflexivity | reflexivity].
  Qed.

  Lemma argRegs_nodup n : NoDup (argRegs n).
  Proof.
    assert (E : reg_class.all reg_class.arg = [10;11;12;13;14;15;16;17]%Z) by (vm_compute; reflexivity).
    rewrite E. destruct (Nat.le_gt_cases 8 n) as [H|H].
    - rewrite firstn_all2 by (cbn; lia). repeat constructor; cbn; intuition lia.
    - do 8 (destruct n as [|n]; [repeat constructor; cbn; intuition lia|]). lia.
  Qed.

  Lemma argRegs_length n : (n <= 8)%nat -> length (argRegs n) = n.
  Proof.
    intros H. rewrite length_firstn. assert (E : reg_class.all reg_class.arg = [10;11;12;13;14;15;16;17]%Z) by (vm_compute; reflexivity).
    rewrite E. cbn. lia.
  Qed.

  Definition loaderD : Loader fitLowering.
  Proof.
    refine (mkLoader srcCore tgtCore fitLowering ldFitsD ldLoadD _ _).
    - intros q t (Hl8 & Hra4 & pos & Hpos & Hal & Hne).
      destruct (put_args (argRegs (length (snd q))) (snd q) (regsOf t) (argRegs_nodup _) (argRegs_length _ Hl8)) as (r1 & E1 & G1 & F1).
      set (r2 := map.put r1 ra ret_addr).
      exists (mkMetricRiscvMachine (mkRiscvMachine r2 (entryOf pos) (Zmod.add (entryOf pos) (bits.of_Z width 4)) (getMem t) (getXAddrs t) (getLog t) (Some nil)) (getMetrics t)).
      exists pos. cbn. refine (conj Hpos _). repeat split.
      + unfold r2. apply map.get_put_same.
      + unfold arg_regs_contain, r2. apply map.getmany_of_list_put_diff; [|exact G1]. intro Hk. exact (ra_not_in_arg_regs _ Hk).
      + unfold r2. rewrite map.get_put_dec. destruct (Z.eqb_spec ra sp) as [e|n]; [vm_compute in e; discriminate|].
        apply F1. exact (sp_not_in_arg_regs _).
      + intros Hi. unfold r2. apply regs_initialized_put.
        intros r Hr. destruct (In_dec Z.eq_dec r (argRegs (length (snd q)))) as [Hin|Hnin].
        { destruct (map.getmany_of_list_exists_elem _ _ _ _ Hin G1) as [v Hv]. exists v. exact Hv. }
        { rewrite (F1 r Hnin). apply Hi. exact Hr. }
    - intros q s t t' Hrel (Hl8 & Hra4 & pos & Hpos & Hal & Hne) (pos' & Hpos' & Hpc & Hnp & Hm & Hx & Hlg & Hmt & Htr & Hra & Hargs & Hsp & Hri).
      rewrite Hpos in Hpos'. injection Hpos' as <-.
      destruct Hrel as (stack_lo & Rdata & Rexec & Hs1 & Hs2 & _ & Hlog & _ & Hmok).
      destruct Hmok as (Hsep & Hxa & _ & _ & Hregs & Hsp0 & Hvm).
      exists pos, stack_lo, Rdata, Rexec, nil.
      refine (conj Hpos (conj Hs1 (conj Hs2 (conj Hpc (conj (fun e => Hne (eq_trans (eq_sym Hpc) e)) (conj Hra (conj Hra4 (conj Hargs (conj _ (conj Htr _)))))))))).
      + unfold logOf in *. rewrite Hlg. exact Hlog.
      + unfold machine_ok in *. rewrite Hm. rewrite Hx.
        refine (conj Hsep (conj Hxa (conj _ (conj (eq_trans Hnp (f_equal (fun x => Zmod.add x (bits.of_Z width 4)) (eq_sym Hpc))) (conj (Hri Hregs) (conj _ (valid_frame t t' Hm Hx Hvm))))))).
        * rewrite Hpc. exact Hal.
        * rewrite Hsp. exact Hsp0.
  Defined.


  (* THE BACKEND OF A WORDIR PROGRAM, over the landed record Alpha.Arch.Backend, unchanged: a core C refined by the source core of the compiled program (a Refine, whose state relation holds the image laid out in memory and the fit's invariant) is accepted; its Lowering is the adapter's Lowering composed with the Refine, its Loader the calling convention carried through the Refine, its outcomes those of the machine. There is no Backend that accepts a bedrock2 core by equality (architect:riscv-end-to-end (3), item riscv-accepts-wordir). The contract has no validity of target states (architect:backend-validity-retire), and the one fact it asks beyond the lowering and the loader, outcomes at every state, is the parameter Hout. *)
  Definition frontBackend {C : Core} (R : Refine C srcCore) (Hout : HasOutcomes tgtCore) : Backend C :=
    mkBackend C tgtCore (composeL fitLowering R) (composeLoader fitLowering R loaderD) Hout.
End Fit.
