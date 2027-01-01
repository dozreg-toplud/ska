import proofs.Link.Compile.SweepRun
import proofs.Link.Compile.SwRun
import proofs.Link.Compile.ManyParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The member step of the roll of a sweep

The second clause of `ManySteps` (`SwStep`, `ManyParts.lean`): `member` at `%must` behind the gate of the sweep's
roll (Hoon 4400 to 4423), against the invariant `ISX`.

* `swDirtyM`, `swFreeM`, `swNeeM`, `swNext`, `sweepOneE_eq`: the restated function `sweepOneE` in parts (by `rfl`);
  `swDirty_restated`, `swFree_restated`, `swNee_restated`: the tests of the Nock's gate (`SwRun.lean`, on the maps of the
  Nock) are the restated function's tests (on the restated function's tables), where the kids of the model are the
  kids the Nock reads.
* **`isx_step_run`**: the step from `ISX` to `ISX`.  A member that is not dirty: the accumulator comes back
  (`swG_no`), nothing moves.  A dirty member: `sweep_step_run` at `%must`, `keep = !free`, the map `top` of the
  invariant, then the gate's `st` (`swG_yes`).  `N.sw` is the gate of the pill (`hNsw`; `classNF` has it by
  `rfl`).
* **`manySw_drv`: the `%must` clause of `ManySteps` is a THEOREM at the instance of the poke**, from the same
  text `HRS` of the gate of `+run-shape` as the `%may` clause (`manyMay_drv`), no further hypothesis.

What is left of the Nock under the clause: `HRS` (a theorem at the instance of the poke: `Shape.hrs_drv`,
`proofs/Link/RunShape/RunShapeDrv.lean`) and T1 (proved, `inlinedText_drv`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The restated function's step in parts -/

/-- `dirty` of the restated function (`sweepOneE`). -/
def swDirtyM (T : Drv.Tab) (scc : List Bell) (st : Drv.Tick) (b : Bell) : Bool :=
  match Drv.get st.ran b with
  | Option.none => true
  | some r => (Drv.kids T scc b).any fun k => decide (r ≤ (Drv.get st.chg k).getD 0)

/-- `free` of the restated function. -/
def swFreeM (st : Drv.Tick) (b : Bell) : Bool :=
  match Drv.get st.ran b with
  | Option.none => true
  | some l => decide (l ≤ st.ned)

/-- `nee` of the restated function: the member had no entry, or its need moved. -/
def swNeeM (ml : Drv.Tbl NeedOrd) (b : Bell) (nd : NeedOrd) : Bool :=
  match Drv.get ml b with
  | Option.none => true
  | some n => n != nd

/-- The restated function's state behind a dirty member. -/
def swNext (st : Drv.Tick) (es : ESw) (b : Bell) (r : SweepOut × ESw) : Drv.Tick × ESw :=
  (⟨true, st.tick + 1, if swNeeM es.1 b r.1.need then st.tick + 1 else st.ned, Drv.put st.ran b (st.tick + 1),
    if r.1.chg then Drv.put st.chg b (st.tick + 1) else st.chg⟩, r.2)

/-- **`sweepOneE` in parts.** -/
theorem sweepOneE_eq (T : Drv.Tab) (scc : List Bell) (top : Drv.Tbl NeedOrd) (C : Drv.Cache) (st : Drv.Tick)
    (es : ESw) (b : Bell) :
    sweepOneE T scc top C (st, es) b =
      if (!swDirtyM T scc st b) = true then some (st, es)
      else (sweepS T scc true (!swFreeM st b) top b C es).map (swNext st es b) := rfl

/-- **`dirty` of the Nock's gate is `dirty` of the restated function**, where the kids agree. -/
theorem swDirty_restated {T : Drv.Tab} {scc : List Bell} {st : Drv.Tick} {kd : FinMap Bell (FinMap Bell Unit)}
    {ran chg : FinMap Bell Nat} {b : Bell} (hk : Drv.kids T scc b = tapKeys (getJuB kd b))
    (hran : ∀ a, Treap.get ran a = Drv.get st.ran a) (hchg : ∀ a, Treap.get chg a = Drv.get st.chg a) :
    swDirty kd ran chg b = swDirtyM T scc st b := by
  unfold swDirty swDirtyM
  rw [hran b, hk]
  cases Drv.get st.ran b with
  | none => rfl
  | some r =>
    show ((Treap.rap (getJuB kd b)).any fun e => decide (r ≤ (Treap.get chg e.1).getD 0)) =
      (tapKeys (getJuB kd b)).any fun k => decide (r ≤ (Drv.get st.chg k).getD 0)
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨e, he, hle⟩
      have h1 : e.1 ∈ rapKeys (getJuB kd b) := List.mem_map.mpr ⟨e, he, rfl⟩
      refine ⟨e.1, (mem_tapKeys _ _).mpr ((mem_rapKeys _ _).mp h1), ?_⟩
      rw [← hchg e.1]
      exact hle
    · rintro ⟨k, hk', hle⟩
      have h1 : k ∈ rapKeys (getJuB kd b) := (mem_rapKeys _ _).mpr ((mem_tapKeys _ _).mp hk')
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      refine ⟨e, he, ?_⟩
      rw [hchg e.1]
      exact hle

/-- `free` of the Nock's gate is `free` of the restated function. -/
theorem swFree_restated {st : Drv.Tick} {ran : FinMap Bell Nat} (hran : ∀ a, Treap.get ran a = Drv.get st.ran a)
    (b : Bell) : swFree ran st.ned b = swFreeM st b := by
  unfold swFree swFreeM
  rw [hran b]
  cases Drv.get st.ran b <;> rfl

/-- `nee` of the Nock's gate is `nee` of the restated function. -/
theorem swNee_restated {X : List Bell} {ml : Drv.Tbl NeedOrd} {mN : FinMap Bell (Straight TM)}
    (hMl : MlNX X ml [] mN) (b : Bell) (nd : NeedOrd) :
    swNee (Treap.get mN b) (holdS nd) = swNeeM ml b nd := by
  have h : Treap.get mN b = (Drv.get ml b).map holdS := hMl.1 b
  unfold swNee swNeeM
  rw [h]
  cases Drv.get ml b <;> rfl

/-! ## The step of the invariant -/

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-- **The member step of the roll of a sweep from the links of the callees** (the second clause of `ManySteps`).
`N.sw` is the gate of the pill's roll (`hNsw`); `kd` is the jug `kids` that the gate reads (`hkids`). -/
theorem isx_step_run {N : ClassN} {W : Option Noun} {c : KX sccs0} {V : Drv.Cache}
    (hVU : CacheLe [] V U) (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none)
    {b : Bell} (hb : b ∈ (S x).1) (hb2 : b ∈ (S x).2) {p : List Bell}
    {top : Drv.Tbl NeedOrd} {e0 : ESw} {y y' : Drv.Tick × ESw} {c1 : KX sccs0}
    (h : sweepOneE T (S x).1 top V y b = some y') (hI : ISX T S n sccs0 N W x c top e0 p y c1)
    (hPc1 : PX (coX sccs0) T S c0 U x c1) (hJ : InlJ T S sccs0 c) (hRT : RTable T S sccs0.rets)
    {L : LongB FinMap} (dn F scN lsN crest0 : Noun) (kd : FinMap Bell (FinMap Bell Unit))
    (hheld : HeldRead lsN b.toNoun (T.held b))
    (hkids : Drv.kids T (S x).1 b = tapKeys (getJuB kd b))
    (hNsw : N.sw = fun topN =>
      swG csiMemBody (memCtxN dn (jugN kd) F (C scN (C lsN (C (A 0) crest0))) compileSccContext) (jugN kd) topN compileSccContext)
    (hinlM : ∀ nm, T.inl b = some nm → ∀ I : FinMap Bell Nomm, InlTab T I →
      ∃ J, inlinedX L n b (setInl c1.1 I) = some (nm, setInl c1.1 J) ∧ inlEnterO T S n I b = some J)
    (hsnd : ∀ nm, T.inl b = some nm → SndD T.code 3 nm)
    (hT1 : ∀ (cc : CacheX) (r : Nomm × CacheX), inlinedX L n b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C lsN (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hRS : ∀ (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd),
      HRS T S sccs0.rets x scN lsN (A 0) (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun y.2.1 top y.2.2 V)
    (hcn : ∀ (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd), MlNX (S x).1 y.2.1 [] mN →
      (∀ a, Treap.get topF a = Drv.get top a) →
      ∀ (k : Bell) (st1 : RSt LS) (cc : CacheX) (nd : NeedOrd),
      PM T S n sccs0 c0 U x c c1 ((S x).2 ++ [b]) cc → ∀ mi : Rets,
      (Drv.senvOf T (S x).1 y.2.1 top (over y.2.2 V)).need k = some nd →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 ((S x).2 ++ [b])) (viewX (coR sccs0.rets) S x)
        (BX (coR sccs0.rets) S x)
        (readM fun e' => (Drv.senvOf T (S x).1 y.2.1 top (over y.2.2 e')).need k) st1 cc (nd, st1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
            (memDoorT (rsGenN st1 (Frame.cacheNoun cc) mi) scN lsN (A 0) (mapN mN)
              (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun))) Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (rsGenN st1 (Frame.cacheNoun c') mi))))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => sweepOneE T (S x).1 top C y b) y c1 y' (ISX T S n sccs0 N W x c top e0 (p ++ [b]) y') := by
  obtain ⟨st, es⟩ := y
  obtain ⟨mN, m0, topN, stN, k, cs, hMl, hMl0, ⟨hSd, hinl⟩, ⟨tm, htm, rfl⟩, ⟨ran, chg, hran, hchg, rfl⟩,
    hany, a0, hpre, hW⟩ := hI
  have hMl : MlNX (S x).1 es.1 [] mN := hMl
  have hran : ∀ a, Treap.get ran a = Drv.get st.ran a := hran
  have hchg : ∀ a, Treap.get chg a = Drv.get st.chg a := hchg
  have hpre : rollB (N.sw (FinMap.toNoun NeedOrd.toNoun tm)) p a0 =
      some (C (C (if st.any then A 0 else A 1) (C (A st.tick) (C (A st.ned) (C (natMapN ran) (natMapN chg)))))
        (C (mapN mN) (Frame.cacheNoun c1.1))) := hpre
  have hdd := swDirty_restated (T := T) (scc := (S x).1) (st := st) hkids hran hchg
  rw [sweepOneE_eq] at h
  cases hd : swDirtyM T (S x).1 st b with
  | false =>
    rw [hd] at h hdd
    have h : some ((st, es) : Drv.Tick × ESw) = some y' := h
    cases h
    refine (armGrowK_const (m := fun _ : Drv.Tick × ESw => some (st, es)) (growLaws_X (coX sccs0) T S x) hPc1 rfl
      ?_).congr (fun e' => ?_)
    · refine ⟨mN, m0, _, _, k, cs, hMl, hMl0, ⟨hSd, hinl⟩, ⟨tm, htm, rfl⟩, ⟨ran, chg, hran, hchg, rfl⟩, hany,
        a0, ?_, hW⟩
      rw [rollB_snoc _ p b a0 _ hpre, hNsw]
      exact swG_no compileSccContext_layer2 _ _ _ kd b _ st.tick st.ned ran chg _ _ hdd
    · show sweepOneE T (S x).1 top e' (st, es) b = some (st, es)
      rw [sweepOneE_eq, hd]
      rfl
  | true =>
    rw [hd] at h hdd
    have h : (sweepS T (S x).1 true (!swFreeM st b) top b V es).map (swNext st es b) = some y' := h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have core := sweep_step_run (c := c) (must := true) (keep := !swFreeM st b) (top := top) (ent := (S x).2)
      hVU hVs hb hr hMl hSd hinl hPc1 hJ hRT tm htm dn (jugN kd) F scN lsN crest0 hheld hinlM hsnd hT1 (hRS mN tm)
      (hcn mN tm hMl htm)
    refine (ArmGrowK.pre (g := ((st, es) : Drv.Tick × ESw)) (fun y : Drv.Tick × ESw => y.2)
      ((core.map (swNext st es b)).run ?_)).congr (fun e' => ?_)
    · rintro c'' - ⟨c', rfl, hNK, hMl', hS', hinl'⟩
      have hfree := swFree_restated (st := st) hran b
      have hnee := swNee_restated hMl b r.1.need
      have hNK' : nock (C csiMemBody (C (C b.toNoun (C (A 1953723757) (C (flag (!swFree ran st.ned b))
          (C (mapN mN) (C (FinMap.toNoun NeedOrd.toNoun tm) (Frame.cacheNoun c1.1))))))
          (memCtxN dn (jugN kd) F (C scN (C lsN (C (A 0) crest0))) compileSccContext))) csiMemBody =
          some (C (flag r.1.chg) (C (mapN (Treap.put mN b (holdS r.1.need)))
            (Frame.cacheNoun (sureSet c'.1 b r.1.sur)))) := by
        rw [hfree]
        exact hNK
      have hgot : Treap.get (Treap.put mN b (holdS r.1.need)) b = some (holdS r.1.need) := by
        rw [Treap.get_put, ite_eq_left rfl]
      have hG := swG_yes compileSccContext_layer2 csiMemBody (memCtxN dn (jugN kd) F (C scN (C lsN (C (A 0) crest0))) compileSccContext)
        (FinMap.toNoun NeedOrd.toNoun tm) kd b (if st.any then A 0 else A 1) st.tick st.ned ran chg mN
        (Treap.put mN b (holdS r.1.need)) (Frame.cacheNoun c1.1) (Frame.cacheNoun (sureSet c'.1 b r.1.sur))
        r.1.chg (holdS r.1.need) hdd hNK' hgot
      rw [hnee] at hG
      refine ⟨Treap.put mN b (holdS r.1.need), m0, _, _, k, cs, hMl', hMl0,
        ⟨hS', hinl'.ent_congr (fun a => ?_)⟩, ⟨tm, htm, rfl⟩,
        ⟨Treap.put ran b (st.tick + 1), if r.1.chg then Treap.put chg b (st.tick + 1) else chg, ?_, ?_, rfl⟩,
        (fun hf => Bool.noConfusion (hf : true = false)), a0, ?_, hW⟩
      · rw [List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim id (fun e => e ▸ hb2), Or.inl⟩
      · intro a
        show Treap.get (Treap.put ran b (st.tick + 1)) a = Drv.get (Drv.put st.ran b (st.tick + 1)) a
        rw [Treap.get_put, drv_get_put]
        by_cases e' : a = b
        · rw [ite_eq_left e', ite_eq_left e'.symm]
        · rw [ite_eq_right e', ite_eq_right (Ne.symm e')]
          exact hran a
      · intro a
        show Treap.get (if r.1.chg then Treap.put chg b (st.tick + 1) else chg) a =
          Drv.get (if r.1.chg then Drv.put st.chg b (st.tick + 1) else st.chg) a
        cases r.1.chg with
        | false => exact hchg a
        | true =>
          show Treap.get (Treap.put chg b (st.tick + 1)) a = Drv.get (Drv.put st.chg b (st.tick + 1)) a
          rw [Treap.get_put, drv_get_put]
          by_cases e' : a = b
          · rw [ite_eq_left e', ite_eq_left e'.symm]
          · rw [ite_eq_right e', ite_eq_right (Ne.symm e')]
            exact hchg a
      · rw [rollB_snoc _ p b a0 _ hpre, hNsw]
        exact hG
    · show sweepOneE T (S x).1 top e' (st, es) b =
        (sweepS T (S x).1 true (!swFreeM st b) top b e' es).map (swNext st es b)
      rw [sweepOneE_eq, hd]
      rfl

end Step

/-! ## The clause at the instance of the poke -/

/-- **The `%must` clause of `ManySteps` at the instance of the poke, from `HRS`.** -/
theorem manySw_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : KC} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm} {func : Bell}
    {c0 U : Drv.Cache} {x : Bell} {sc : FinMap Bell Unit}
    (hB : InvB lib L) (hfc : ∃ e, Treap.get L.code func = some e)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs0.sccs)
    (hscc : ∀ a, Treap.has scc a = true ↔ CReach L.code func a ∧ CReach L.code a func)
    (hinl : InlInv L j inl) (hkey : Treap.get sccs0.sccs func = some scc) (hx : CReach L.code func x)
    (hS1 : (ordX sccFuelX L j sccs0.sccs scc x).1 = tapKeys sc)
    (hRT : RTable (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets)
    (hRS : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd)
      (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache),
      HRS (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets x (FinMap.setNoun sc)
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
        (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun ml top run V) :
    ManyAt lib (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) ((Treap.tap L.code).length + 1)
      sccs0 c0 U x (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) compileSccContext
      (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f) (callsNoun L)
      (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) (InlJ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0)
      (fun c cR V => SwStep (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1) sccs0 c0 U x
        (classNF L (tabX sccFuelX L j sccs0.sccs scc inl) sc (Frame.codeNoun L.code)
          (Frame.jetsNoun j pend) (FinMap.toNoun Frame.heldNoun j.held) (A 0) compileSccContext cR.1
          ((orderM (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc)).getD []))
        (manyW Gen.CompileScc.formula3 sc (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
          (A 0) compileSccContext c) c V) := by
  intro c cR hPc hJc hsure V hVU hVn hVs hleafX top e0 p b q hsplit y y' c1 hsw hPc1 hI
  have hs : SccIs L.code (sccX sccFuelX L sccs0.sccs scc) := sccT_is (sccX_sccT sccFuelX_ok hS hin hscc)
  have hb2 : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).2 := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  have hb : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).1 := (sccOrd_mem _ _ x b).mp hb2
  have hcb : CReach L.code func b := hx.trans ((hs.1 x b).mp hb).1
  have hsnd : ∀ nm, (tabX sccFuelX L j sccs0.sccs scc inl).inl b = some nm →
      SndD (tabX sccFuelX L j sccs0.sccs scc inl).code 3 nm := by
    intro nm hnm
    obtain ⟨e, he⟩ := creach_code hin hx hfc
    exact sndD_member (QRet.tabOK_tabX hB sccFuelX sccs0.sccs scc inl)
      (membersX hB hcov hin hS hscc hinl (b := x) (by rw [he]; rfl)) hb2 hnm
  have hkids : Drv.kids (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc x).1 b =
      tapKeys (getJuB (kidsJ L sc) b) := by
    rw [hS1]
    exact kids_kidsTap L _ (tabX_calls sccFuelX L j sccs0.sccs scc inl) sc b (hS1 ▸ hb)
  refine isx_step_run hVU hVs hb hb2 hsw hI hPc1 hJc hRT (L := L)
    (flag (Drv.alone (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc))) Gen.CompileScc.formula3
    (FinMap.setNoun sc) (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
    (Frame.cacheNoun cR.1) (kidsJ L sc) (heldRead_long _ _ _ j.held b) hkids rfl ?_ hsnd (inlinedText_drv L j pend _ b)
    (fun mN topF => hRS b mN topF y.2.1 top y.2.2 V)
    (fun mN topF hMl htop k st1 cc nd hPM mi hnd =>
      leafS_drv (RunSpec.Drv.tabX_hot sccFuelX L j sccs0.sccs scc inl) hS1 hJc hleafX
        ((ordX sccFuelX L j sccs0.sccs scc x).2 ++ [b]) b y.2.1 top y.2.2 c1 mN topF hMl htop k st1 cc nd mi hPM hnd)
  intro nm hnm I hI'
  obtain ⟨J, h1, h2, -⟩ := inlinedX_closing hcov hin hS hscc hinl hkey c1.1 c1.2 hcb hnm I hI'
  exact ⟨J, h1, h2⟩

end Formalization.Link
