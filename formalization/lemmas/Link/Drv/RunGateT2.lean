import lemmas.Link.Drv.LeafDoor
import lemmas.Link.Mono.MeanKonst
import lemmas.Link.Mold.Goal
import lemmas.Link.GrowSf
import lemmas.Link.State.FlagsIn
import lemmas.Link.State.ColeRing
import lemmas.Link.Shape.RunShapeDrv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The field `t2` of the cut from the kit's gate of `+run` (track DRV, run nine, 2026-12-24)

The trap of `+run` will end as a generated theorem of the gate, `«s6/comp/$/run».l2` (entry `'s6/comp/$/run/$'` of
track PIL's `tools/linkgen/spec.txt`).  This file pays, BEFORE the trap exists, every binder of that theorem at the
instance of the cut, so that the field `t2` of `NaryParts` (`GateEq.lean`) is one application the day the gate
lands.

* **`RunGateStmt D fRun fCn`**: the statement of the gate, copied word for word from PIL's scratch table
  (`lemmas/Link/Gen/XRT/L2.lean` in the worktree of track PIL; the text is PIL 13's stable copy
  `S/pil/GATE-RUN-STMT.txt` as written 2026-12-24 11:11 from the kit head `4ab67e111`: with the binders `hless`
  of track RUM, `hlib` and `hcr` (the text of 11:48, kit head `dbeb949a7` plus `hcr`), and at the constants `CGoalL.done`, `[]`, `Option.none` for goal, region and `sup`).
  Three names of the table are parameters, since the table is not in the tree: `D` stands for `den st run_ctxK`
  (what the bell of the gate knows of its subject), `fRun` for the formula of the gate (`fol87` there), `fCn` for
  the formula of the gate of `+callee-need` (`fol5` there).  The set type `S` of the table is `LS`.
* **`t2_of_gate`**: `RunGateStmt D runFol Gen.Cnd.fol1 → HT2 ..` at the table `tabX ..` of the state and the door
  that holds the state's `code.long-ska`, `jets.long-ska`, with `jets-hot = ~`: the text of the field `t2`, under
  the hypotheses that `bodyLink_drv` and MONO's `bodyOne_parts` hold at their calls (`InvB`, `FlagsOK`,
  `CallsCover`, `CallsIn`, `SccsOK`, the class, `InlInv`), plus
    - `hD`: `D` at the door of `member` (a `den_fit` the day the table is in the tree, as `cl_den` of `MemT3.lean`);
    - **`hfi : FlagsIn j.flags L.code`: a bell with flags has code** (`lemmas/Link/State/FlagsIn.lean`, track
      RING, run two).  The binders `hcod`, `hpure` are equalities of functions over all bells, and the code
      table of the door has no entry at a bell without code; `InvXW` / `InvXN` give only the converse
      (`FlagsOK`).  By the ruling of "main" (06:14) the clause is an antecedent of the five texts of the cut,
      right after `ColeRing` (common since `691566557`): at the callers of the field it is the binder `hF`.

How each binder is paid: `h_code` from `codeNoun_tab` (the table is `codeTabOf j.flags L.code`), `hcall`
(`memPay_s6846`), `hl2`, `hl1`, `hjh`, `hlib` (`RunT2.memPay_lib`) by the payload; `hcod`, `hpure` from `RunT2.codeTab_pure` (needs `hfi`);
`hring`, `hsof` by `rfl`; **`hcr` (every value of `call.cole` is the noun of a ring: the direct call of `%2`
reads its ring there) by the new hypothesis `hcr : ColeRing j.cole` of `t2_of_gate`, which the caller of the field
has as the antecedent `ColeRing s.jets.cole` of `NaryPartsAtL` (ruling of "main", 2026-12-24 11:40)**; `hsnd_eq`, `hsnd` from `Shape.codeTab_nomm`; `hless` (a bell with code is not `%void`)
from `scan_less`; `hkonst` from `meanKonstC_meanKonstF`;
`hmk` from `T.inl b = some nm` (`RunT2.inlX_callB`: every bell that the inlined nomm names is reached by calls
from `b`, so it has code; then `meanKonstC_ret` of track MONO); the laws `L` (`growLaws_X`), `W`, the leaf `hcn`
and the tie `hsur` are the antecedents of `HT2`.

NO COPY IS LEFT (run ten): the read of the door's code table is helper k30's `Shape.codeTab_nomm`
(`lemmas/Link/Shape/RunShapeDrv.lean`), the list `meanB` is PIL's (`lemmas/Link/GrowSf.lean`). -/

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
theorem codeTab_flags (fl : FinMap Bell (Bool × Bool)) (code : FinMap Bell (VarEntry FinMap)) {b : Bell}
    {m : Nomm} (hm : realOf code b = some m) : ∃ p, (codeTabOf fl code).flags b = some p := by
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm
  have he' : code.1 b = some e := he
  refine ⟨(fl.1 b).getD (false, false), ?_⟩
  show ((code.1 b).map fun e => (e.nomm, (fl.1 b).getD (false, false))).map (·.2) = _
  rw [he']; rfl

/-- **The flags `pure` of the door's code table are the model's `flagX`**, where the flags and the code have the
same bells: `FlagsOK` (a bell with code has flags) and `FlagsIn` (a bell with flags has code). -/
theorem codeTab_pure {fl : FinMap Bell (Bool × Bool)} {code : FinMap Bell (VarEntry FinMap)} (hf : FlagsOK code fl)
    (hfi : FlagsIn fl code) :
    (codeTabOf fl code).pure = fun b => (Treap.get fl b).map (·.1) := by
  funext b
  show ((code.1 b).map fun e => (e.nomm, (fl.1 b).getD (false, false))).map (fun e => e.2.1) = (fl.1 b).map (·.1)
  cases hc : code.1 b with
  | none =>
    cases hp : fl.1 b with
    | none => rfl
    | some p =>
      obtain ⟨e, he⟩ := hfi b p hp
      have he' : code.1 b = some e := he
      rw [hc] at he'; cases he'
  | some e =>
    obtain ⟨p, hp⟩ := hf b e hc
    have hp' : fl.1 b = some p := hp
    rw [hp']; rfl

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
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  rw [e] at h
  have hin' : inlinedM (scanTab L (flagX j) (fun b => Treap.get j.cole b))
      (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX sccFuelX L sccs scc))
      (rkOf L.code b + 1) b = some nm := h
  have hcm : ∃ m', (scanTab L (flagX j) (fun b => Treap.get j.cole b)).code b = some m' := by
    cases hc : (scanTab L (flagX j) (fun b => Treap.get j.cole b)).code b with
    | none => simp [inlinedM, hc] at hin'
    | some m' => exact ⟨m', rfl⟩
  obtain ⟨r, hr, -, hrc⟩ := inlinedM_retC (T := scanTab L (flagX j) (fun b => Treap.get j.cole b))
    (S := sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX sccFuelX L sccs scc))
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

/-- **`+mean-konst` on the door's code table returns at every bell with code** (`meanKonstC_ret` of track MONO at
the table of the state). -/
theorem meanKonst_code {lib : Lib} {L : LongB FinMap} (hI : InvB lib L) (fl : FinMap Bell (Bool × Bool))
    {b : Bell} {m : Nomm} (hm : realOf L.code b = some m) : ∃ v, meanKonstC (codeTabOf fl L.code) b = some v :=
  meanKonstC_ret (codeTabOf fl L.code) b (by rw [Shape.codeTab_nomm]; exact hm) (scan_a10 hI b m hm) fun k hk => by
    obtain ⟨m', hm'⟩ := scan_closed hI b m hm k (infoB_sub_callB m k hk)
    exact codeTab_flags fl L.code hm'

/-- The read of `code.long-ska` in the payload of the door of `member`. -/
theorem memPay_s52 (scN codeN restN jhN mlN bN : Noun) :
    slot? 52 (memPay scN (C codeN restN) jhN mlN bN) = some codeN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

/-- The library core in the payload of the door of `member` (the binder `hlib` of the gate, PIL 13, 2026-12-24:
the committed link of `+mean-konst` asks 1023 of the door's core, which is 255 of the payload). -/
theorem memPay_lib (scN lsN jhN mlN bN : Noun) : slot? 255 (memPay scN lsN jhN mlN bN) = some Pill.lib :=
  (slot_part (memPay_ctx scN lsN jhN mlN bN) (by rfl) (by rfl) (by rfl)).symm.trans Shape.drvK_lib

end RunT2

/-! ## The statement of the gate -/

/-- **The statement of the kit's gate of `+run`**, word for word from `«s6/comp/$/run».l2` of track PIL's scratch
table (`lemmas/Link/Gen/XRT/L2.lean`, as written to `S/pil/GATE-RUN-STMT.txt` 2026-12-24 11:11, kit head `4ab67e111`:
with `hless`, `hlib` and `hcr` (PIL's text of 11:48), at the constants `CGoalL.done`, `[]`, `Option.none` for the goal, the region and `sup`), with the table's `den st run_ctxK` as `D`, its
formula of the gate as `fRun`, its formula of the gate of `+callee-need` as `fCn`, its set type `S` as `LS`. -/
def RunGateStmt (D : Noun → Prop) (fRun fCn : Noun) : Prop :=
  ∀ (lib : Lib) {bat pay sofs : Noun} (g : GenSf (TreapMap Hoon.mugF)) (c : CacheX)
    (hctx : D (C bat (C (genSfNoun g (Frame.cacheNoun c) sofs) pay))) (nomm : Nomm)
    (hrun : g.g.drop = false)
    (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (hjh : slot? 54 pay = some (A 0)) (hlib : slot? 255 pay = some Pill.lib)
    {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop)
    (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B)
    (env : ε → CallEnv) (e0 : ε) (W : RunLaws Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab)
    (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod))
    (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm))
    (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure)
    (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void)
    (hring : (env e0).ring = fun b => Ana.Treap.get callm b)
    (hcr : ∀ (bc : Bell) (u : Noun), Ana.Treap.get callm bc = some u → (ringOfNoun u).toNoun = u)
    (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm)
    (hsur : ∀ (c1 : CacheX) (b : Bell) (nd : NeedOrd), P c1 → (env (E c1)).need b = some nd →
      (env e0).need b = some nd → calleeSureX c1 b = (env e0).sure b)
    (hsof : ∀ e m p q b nd, (env e).sof m p q b nd =
      SkaModel.RunSpec.Drv.sofTestS snd (env e).cod (env e).sure m p q b nd)
    (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm)
    (hsup : ∀ s, (Option.none : Option Nomm) = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s)
    (hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v)
    (hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX)
      (nd : NeedOrd), g1.drop = false → P c1 → (env e0).need b = some nd →
      ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1
        (nd, ⟨g1, soft1, sofp1⟩)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fCn (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs)
            pay)))) fCn =
            some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs))))),
    P c → ∀ r, runLCS2 (Map := TreapMap Hoon.mugF) (env e0) snd (Option.none : Option Nomm) nomm
        (CGoalL.done : CGoalL LS) ([] : List Nat) g = some r →
      ArmGrow R P E B (fun e => runLCS2 (Map := TreapMap Hoon.mugF) (env e) snd (Option.none : Option Nomm) nomm
          (CGoalL.done : CGoalL LS) ([] : List Nat)) g c r
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fRun (C (C (flag false) (C nomm.toNoun (C (goalNoun (CGoalL.done : CGoalL LS))
            (C (listNoun A ([] : List Nat)) (unitNoun Nomm.toNoun (Option.none : Option Nomm))))))
            (C bat (C (genSfNoun g (Frame.cacheNoun c) sofs) pay)))) fRun =
            some (Tone.zero (C (nextNoun r.1) (genSfNoun r.2 (Frame.cacheNoun c') sofs))))

/-! ## The field `t2` from the gate -/

/-- **The callee text T2 at the instance of the cut, from the kit's gate of `+run`**: every binder of the gate is
paid at the table of the state and the door of `member` (see the head of the file).  `hD` is the `den` of the
gate's context at the door; `hfi` is "a bell with flags has code" (`FlagsIn`), the binder `hF` of the callers of
the field. -/
theorem t2_of_gate {D : Noun → Prop} (H : RunGateStmt D runFol Gen.Cnd.fol1)
    {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs}
    {sccs : FinMap Bell (FinMap Bell Unit)} {scc : FinMap Bell Unit} {func : Bell} {inl : FinMap Bell Nomm}
    (hI : InvB lib L) (hfl : FlagsOK L.code j.flags) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl)
    (hfi : FlagsIn j.flags L.code) (hcr : ColeRing j.cole)
    (x : Bell) (scN pend callsN mlN bN : Noun)
    (hD : ∀ (c : CacheX), D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN bN))
    (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    HT2 (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) x scN
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN bN ml run V := by
  intro P W hleaf hsure nm b hb hbN hinlb hsnd c hPc rs hrs
  have hnomm : (codeTabOf j.flags L.code).nomm = (tabX sccFuelX L j sccs scc inl).code :=
    Shape.codeTab_nomm j.flags L.code
  have hpur : (codeTabOf j.flags L.code).pure = (tabX sccFuelX L j sccs scc inl).flag :=
    RunT2.codeTab_pure hfl hfi
  have hcalls := RunT2.inlX_callB hI hcov hin hS hscc hinl hinlb
  exact H rpLib (bat := memBat) (pay := memPay scN (C (Frame.codeNoun j.flags L.code)
      (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN bN) (sofs := A 0) (GenSf.ofGen gen0) c (hD c) nm
    rfl (pay_l2 _ _ _ _ _) (pay_l1 _ _ _ _ _) (memPay_s54 _ _ _ _ _)
    (RunT2.memPay_lib _ _ _ _ _)
    (RX cacheOf (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) x) P
    (viewX cacheOf (ordX sccFuelX L j sccs scc) x) (BX cacheOf (ordX sccFuelX L j sccs scc) x)
    (growLaws_X cacheOf (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) x)
    (fun C => Drv.envOf (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc x).1 ml [] (over run C)) V W
    (sndOf (tabX sccFuelX L j sccs scc inl).code) (codeTabOf j.flags L.code) j.cole
    ((RunT2.memPay_s52 _ _ _ _ _ _).trans (congrArg some (codeNoun_tab j.flags L.code)))
    (memPay_s6846 _ _ _ _ _ _ j pend)
    (by rw [hpur]; rfl) (by rw [hpur]; rfl)
    (fun b' m h => scan_less hI b' m (by rw [← Shape.codeTab_nomm j.flags L.code]; exact h)) rfl hcr
    (fun b' v hv => by
      have h2 := meanKonstC_meanKonstF _ _ _ hv
      rw [hnomm, hpur] at h2
      show (Drv.konstOf (tabX sccFuelX L j sccs scc inl) b').getD Option.none = v
      unfold Drv.konstOf
      rw [h2]; rfl)
    (by rw [hnomm])
    hsure (fun e m p q b' nd => rfl)
    (by rw [hnomm]; exact hsnd) (fun s hs => by cases hs)
    (fun b' hb' => by
      obtain ⟨m', hm'⟩ := hcalls b' (RunT2.meanB_sub_callB nm b' hb')
      exact RunT2.meanKonst_code hI j.flags hm')
    (fun b' g1 soft1 sofp1 c1 nd hd hP1 hnd => hleaf b' ⟨g1, soft1, sofp1⟩ c1 nd hd hP1 hnd)
    hPc rs hrs

end Formalization.Link

#print axioms Formalization.Link.RunT2.meanB_sub_callB
#print axioms Formalization.Link.RunT2.codeTab_pure
#print axioms Formalization.Link.RunT2.inlX_callB
#print axioms Formalization.Link.RunT2.meanKonst_code
#print axioms Formalization.Link.RunT2.memPay_lib
#print axioms Formalization.Link.t2_of_gate
