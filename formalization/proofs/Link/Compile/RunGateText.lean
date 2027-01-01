import proofs.Link.Compile.LeafDoor
import proofs.Link.Mono.MeanKonst
import proofs.Link.Molds.Goal
import proofs.Link.Support.GrowFormSoft
import proofs.Link.State.OkX
import proofs.Total.InstanceX
import proofs.Link.RunShape.RunShapeDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The field `runGate` of `NaryParts` from the generated link of the gate of `+run`

The link of the gate of `+run` with the flag `mono` not set is the generated theorem `«s6/comp/$/run».link` of the table
`RunTrap` (`proofs/generated/Link/RunTrap/SecondFact/s6_comp_run.lean`).  This file takes its statement as a hypothesis and
proves every binder of it at the instance that the field `runGate` of `NaryParts` (`CompiledLinks.lean`) asks for.
`proofs/Link/Mono/RunParts.lean` supplies the generated theorem (`runGate_tab`), and so the hypothesis is discharged
there.

* **`RunGateStmt D fRun fCn`**: the statement of the gate, word for word that of the generated link, at the constants
  `CGoalL.done` and `[]` for the goal and the region.  Three names of the table are parameters, so
  that this file does not import the table: `D` stands for what the bell of the gate knows of its subject (`fits` of the
  context of the row), `fRun` for the formula of the gate (`formula87` there), `fCn` for the formula of the gate of
  `+callee-need` (`formula5` there).  The set type `S` of the table is `LS`.
* **`runGateText_of_gate`**: `RunGateStmt D runFol Gen.CalleeNeed.formula1 → RunGateText ..` at the table `tabX ..` of the state and the door
  that holds the state's `code.long-ska`, `jets.long-ska`, with `jets-hot = ~`: the text of the field `runGate`, under
  the hypotheses that `bodyLink_drv` and `bodyOne_parts` hold at their calls (`InvB`, `CallsCover`,
  `CallsIn`, `SccsOK`, the class, `InlInv`), plus
    - `hD`: `D` at the door of `member` (`run_door_at` of `proofs/Link/Mono/RunDoor.lean`).  The binders `hcod`,
      `hpure` are equalities of functions over all bells: the door's code table and the model read the nomm and
      the flags off the same entries (`RunT2.codeTab_pure`).

How each binder is proved: `h_code` from `codeNoun_tab` (the table is `codeTabOf L.code`), `hcall`
(`memPay_s6846`), `hl2`, `hl1`, `hjh`, `hlib` (`RunT2.memPay_lib`) by the payload; `hcod`, `hpure` from
`RunT2.codeTab_pure`; `hring`, `hsof` by `rfl`; `hsnd_eq`,
`hsnd` from `Shape.codeTab_nomm`; `hless` (a bell with code is not `%void`) from `scan_less`; `hkonst` from
`meanKonstC_meanKonstF`; `hmk` from `T.inl b = some nm` (`RunT2.inlX_callB`: every bell that the inlined nomm names is
reached by calls from `b`, so it has code; then `meanKonstC_ret`); the laws `L` (`growLaws_X`), `W`, the leaf `hcn` and
the tie `hsur` are the antecedents of `RunGateText`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

namespace RunT2

/-- The bell of a `%mean` is one of the bells that the nomm names. -/
theorem meanB_sub_callB : ∀ (nm : Nomm) (b : Bell), b ∈ meanB nm → b ∈ callB nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n0 a => intro b hb; simp [meanB] at hb
  | n1 x => intro b hb; simp [meanB] at hb
  | n2 p q info ihp ihq =>
    intro b hb
    cases info with
    | none =>
      simp only [meanB, callB, List.mem_append] at hb ⊢
      exact hb.imp (ihp b) (ihq b)
    | some bk =>
      obtain ⟨b', k⟩ := bk
      simp only [meanB, callB, List.mem_cons, List.mem_append] at hb ⊢
      exact Or.inr (hb.imp (ihp b) (ihq b))
  | n3 p ih => intro b hb; exact ih b hb
  | n4 p ih => intro b hb; exact ih b hb
  | n5 p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n6 p q r ihp ihq ihr =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (Or.imp (ihq b) (ihr b))
  | n7 p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n10 a v q ihv ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihv b) (ihq b)
  | n11s tag q body ih => intro b hb; exact ih b hb
  | n11d tag h q body ihh ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihh b) (ihq b)
  | n12 p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | mean p b' q body k ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_cons, List.mem_append] at hb ⊢
    exact hb.imp id (Or.imp (ihp b) (ihq b))

/-! ## The code table of the door, read as the model reads the state -/

/-- A bell with code has flags in the door's code table. -/
theorem codeTab_flags (code : FinMap Bell (VarEntry FinMap)) {b : Bell}
    {m : Nomm} (hm : realOf code b = some m) : ∃ p, (codeTabOf code).flags b = some p := by
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm
  have he' : code.1 b = some e := he
  refine ⟨e.flags, ?_⟩
  show ((code.1 b).map fun e => (e.nomm, e.flags)).map (·.2) = _
  rw [he']; rfl

/-- **The flags `pure` of the door's code table are the model's `flagX`**: both are read off the entries. -/
theorem codeTab_pure (L : LongB FinMap) : (codeTabOf L.code).pure = flagX L := by
  funext b
  show ((L.code.1 b).map fun e => (e.nomm, e.flags)).map (fun e => e.2.1) = ((L.code.1 b).map (·.flags)).map (·.1)
  cases L.code.1 b <;> rfl

/-! ## The bells of the inlined nomm have code -/

/-- **Every bell that the inlined nomm of `b` names is reached by calls from `b`**, at the table of the instance
(the step inside `ask_creach_scan`, `NockSide.lean`, with `callB` in place of the asks), and `b` has code. -/
theorem inlX_callB {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs}
    {sccs : FinMap Bell (FinMap Bell Unit)} {scc : FinMap Bell Unit} {func : Bell} {inl : FinMap Bell Nomm}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) {b : Bell} {nm : Nomm}
    (h : (tabX sccFuelX L j sccs scc inl).inl b = some nm) :
    ∀ k ∈ callB nm, ∃ m, realOf L.code k = some m := by
  rw [tabX_eq hinl (sccX_sccT sccFuelX_ok hS hin hscc)] at h
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  rw [e] at h
  have hin' : inlinedM (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
      (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX sccFuelX L sccs scc))
      (rkOf L.code b + 1) b = some nm := h
  have hcm : ∃ m', (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no))).code b = some m' := by
    cases hc : (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no))).code b with
    | none => simp [inlinedM, hc] at hin'
    | some m' => exact ⟨m', rfl⟩
  obtain ⟨r, hr, -, hrc⟩ := inlinedM_retC (T := scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
    (S := sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b)
        (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX sccFuelX L sccs scc))
    (rk := rkOf L.code) (C := fun a c => CReach L.code a c) (scan_a10 hI) (fun b => sccIs_self hs b)
    (downU_scan hcov hs _ _) (inlOK_scan hI hcov hs _ _)
    (fun a m' c ha hc => CReach.one (calls_of_callB hcov ha hc))
    (fun a m' c x ha hc hx => (CReach.one (calls_of_callB hcov ha (infoB_sub_callB m' c hc))).trans hx)
    (rkOf L.code b + 1) b hcm (Nat.lt_succ_self _)
  rw [hin'] at hr
  cases hr
  intro k hk
  obtain ⟨m', hm'⟩ := hcm
  obtain ⟨e0, he0, -⟩ := Option.map_eq_some_iff.mp (show realOf L.code b = some m' from hm')
  obtain ⟨ek, hek⟩ := creach_code hin (hrc k hk) ⟨e0, he0⟩
  exact ⟨ek.nomm, by show (Treap.get L.code k).map (·.nomm) = _; rw [hek]; rfl⟩

/-- **`+mean-konst` on the door's code table returns at every bell with code** (`meanKonstC_ret` at the table of the
state). -/
theorem meanKonst_code {lib : Lib} {L : LongB FinMap} (hI : InvB lib L)
    {b : Bell} {m : Nomm} (hm : realOf L.code b = some m) : ∃ v, meanKonstC (codeTabOf L.code) b = some v :=
  meanKonstC_ret (codeTabOf L.code) b (by rw [Shape.codeTab_nomm]; exact hm) (scan_wf hI b m hm)
    (scan_a10 hI b m hm) fun k hk => by
    obtain ⟨m', hm'⟩ := scan_closed hI b m hm k (infoB_sub_callB m k hk)
    exact codeTab_flags L.code hm'

/-- The read of `code.long-ska` in the payload of the door of `member`. -/
theorem memPay_s52 (scN codeN restN jhN mlN bN : Noun) :
    slot? 52 (memPay scN (C codeN restN) jhN mlN bN) = some codeN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

/-- The library core in the payload of the door of `member` (the binder `hlib` of the gate:
the committed link of `+mean-konst` asks 1023 of the door's core, which is 255 of the payload). -/
theorem memPay_lib (scN lsN jhN mlN bN : Noun) : slot? 255 (memPay scN lsN jhN mlN bN) = some Pill.lib :=
  (slot_part (memPay_ctx scN lsN jhN mlN bN) (by rfl) (by rfl) (by rfl)).symm.trans Shape.compileSccContext_lib

end RunT2

/-! ## The statement of the gate -/

/-- **The statement of the gate of `+run`**, word for word that of the generated link `«s6/comp/$/run».link`, at the
constants `CGoalL.done` and `[]` for the goal and the region, with the table's `fits st run_context` as `D`, its
formula of the gate as `fRun`, its formula of the gate of `+callee-need` as `fCn`, its set type `S` as `LS`. -/
def RunGateStmt (D : Noun → Prop) (fRun fCn : Noun) : Prop :=
  ∀ (lib : Lib) {bat pay sofs : Noun} (g : GenSf (TreapMap Hoon.mugF)) (c : CacheX)
    (hctx : D (C bat (C (genSfNoun g (Frame.cacheNoun c) sofs) pay))) (nomm : Nomm)
    (hrun : g.g.drop = false)
    (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (hjh : slot? 54 pay = some (A 0)) (hlib : slot? 255 pay = some Pill.lib)
    {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop)
    (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B)
    (mine : Rets) (hmine : slot? 3 sofs = some mine.toNoun) (env : ε → CallEnv) (e0 : ε) (W : RunLaws Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab)
    (callm : FinMap Bell Ring) (h_code : slot? 52 pay = some (codeTabNoun cod))
    (hcall : slot? 6846 pay = some (FinMap.toNoun Ring.toNoun callm))
    (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure)
    (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void)
    (hring : (env e0).ring = fun b => Ana.Treap.get callm b)
    (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm)
    (hsur : ∀ (c1 : CacheX) (b : Bell) (nd : NeedOrd), P c1 → (env (E c1)).need b = some nd →
      (env e0).need b = some nd → calleeSureX c1 b = (env e0).sure b)
    (hsof : ∀ e m p q b nd, (env e).sof m p q b nd =
      SkaModel.RunSpec.Drv.sofTestS (env e).cod (env e).sure m p q b nd)
    (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm)
    (hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v)
    (BR : List Bell) (hcrets : ∀ k ∈ BR, ∀ (c1 : CacheX), P c1 → ∀ rt, (env e0).rets k = some rt →
      Treap.get c1.rest.rets k = some rt)
    (hinr : ∀ bi ∈ nommCallees nomm, bi ∈ BR) (henv : (env e0).mine = mine)
    (hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX)
      (nd : NeedOrd), g1.drop = false → P c1 → (env e0).need b = some nd →
      ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1
        (nd, ⟨g1, soft1, sofp1⟩)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fCn (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs)
            pay)))) fCn =
            some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs))))),
    P c → ∀ r, runLCS2 (Map := TreapMap Hoon.mugF) (env e0) snd nomm
        (CGoalL.done : CGoalL LS) ([] : List Nat) g = some r →
      ArmGrow R P E B (fun e => runLCS2 (Map := TreapMap Hoon.mugF) (env e) snd nomm
          (CGoalL.done : CGoalL LS) ([] : List Nat)) g c r
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fRun (C (C (flag false) (C nomm.toNoun (C (goalNoun (CGoalL.done : CGoalL LS))
            (listNoun A ([] : List Nat)))))
            (C bat (C (genSfNoun g (Frame.cacheNoun c) sofs) pay)))) fRun =
            some (Tone.zero (C (nextNoun r.1) (genSfNoun r.2 (Frame.cacheNoun c') sofs))))

/-! ## The field `runGate` from the gate -/

/-- **The callee text T2, from the generated link of the gate of `+run`**: every binder of the gate is
proved at the table of the state and the door of `member` (see the head of the file).  `hD` is the `fits` of the
gate's context at the door. -/
theorem runGateText_of_gate {D : Noun → Prop} (H : RunGateStmt D runFol Gen.CalleeNeed.formula1)
    {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs}
    {sccs : FinMap Bell (FinMap Bell Unit)} {scc : FinMap Bell Unit} {func : Bell} {inl : FinMap Bell Nomm}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl)
   
    (x : Bell) (scN pend callsN mlN bN : Noun)
    (hD : ∀ (c : CacheX) (mi : Rets), D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (C (A 0) mi.toNoun)) scN
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) mlN bN))
    (R : RTbl) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    RunGateText (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) R x scN
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) mlN bN ml run V := by
  intro P mi W hleaf hsure nm b hb hbN hinlb hsnd hcrets c hPc rs hrs
  have hnomm : (codeTabOf L.code).nomm = (tabX sccFuelX L j sccs scc inl).code :=
    Shape.codeTab_nomm L.code
  have hpur : (codeTabOf L.code).pure = (tabX sccFuelX L j sccs scc inl).flag :=
    RunT2.codeTab_pure L
  have hcalls := RunT2.inlX_callB hI hcov hin hS hscc hinl hinlb
  exact H rpLib (bat := memBat) (pay := memPay scN (C (Frame.codeNoun L.code)
      (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) mlN bN) (sofs := C (A 0) mi.toNoun) (GenSf.ofGen gen0) c (hD c mi) nm
    rfl (pay_layer2 _ _ _ _ _) (pay_layer1 _ _ _ _ _) (memPay_s54 _ _ _ _ _)
    (RunT2.memPay_lib _ _ _ _ _)
    (RX (coR R) (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) x) P
    (viewX (coR R) (ordX sccFuelX L j sccs scc) x) (BX (coR R) (ordX sccFuelX L j sccs scc) x)
    (growLaws_X (coR R) (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) x)
    mi (by simp [slot?, axisPath, axisPathFuel, slotAtPath]) (fun C => (Drv.envOf (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc x).1 ml [] (over run C)).withMine mi) V W
    (sndOf (tabX sccFuelX L j sccs scc inl).code) (codeTabOf L.code) j.cole
    ((RunT2.memPay_s52 _ _ _ _ _ _).trans (congrArg some (codeNoun_tab L.code)))
    (memPay_s6846 _ _ _ _ _ _ j pend)
    (by rw [hpur]; rfl) (by rw [hpur]; rfl)
    (fun b' m h => scan_less hI b' m (by rw [← Shape.codeTab_nomm L.code]; exact h)) rfl
    (fun b' v hv => by
      have h2 := meanKonstC_meanKonstF _ _ _ hv
      rw [hnomm, hpur] at h2
      show (Drv.konstOf (tabX sccFuelX L j sccs scc inl) b').getD Option.none = v
      unfold Drv.konstOf
      rw [h2]; rfl)
    (by rw [hnomm])
    hsure (fun e m p q b' nd => rfl)
    (by rw [hnomm]; exact hsnd)
    (fun b' hb' => by
      obtain ⟨m', hm'⟩ := hcalls b' (RunT2.meanB_sub_callB nm b' hb')
      exact RunT2.meanKonst_code hI hm')
    (nommCallees nm) hcrets (fun _ h => h) rfl
    (fun b' g1 soft1 sofp1 c1 nd hd hP1 hnd => hleaf b' ⟨g1, soft1, sofp1⟩ c1 nd hd hP1 hnd)
    hPc rs hrs

end Formalization.Link
