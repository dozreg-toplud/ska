import proofs.Link.Compile.SweepStep
import proofs.Link.Compile.MemSweep
import proofs.Link.Compile.LeafDoor

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The member step of a sweep from the links of the callees

The counterpart of `MemRun.lean` and `LeafDoor.lean` for `member` outside `%done`.

* `leafS_drv`: the leaf of `HRS` (`ShapeGate.lean`) is PROVED: the Nock of `+callee-need` at the door of `member`
  with `top`, in the growing form at the predicate `PM` of the walk, from the leaf that `BodyOne` hands in
  (`NLeafX` at the formula and the context of `+callee-compiled`).  It is the row of `+callee-need` of table
  `CalleeNeed` at the door `memDoorT` with `gen` of the shape walk (`rsGenN st1`: the bunt with `id-gen` and `sofs`);
  the model's read is the row's by `senvOf_need_G`.
* **`sweep_step_run`**: the member step of the restated function `sweepS` (any mode, `keep`, `top`) from `HRS` of that
  member, T1 (`+inlined`) and the leaf: behind it the gate `member` on `[b mode keep map-local top cache(c1)]` returned
  `[chg (put map-local b [need 0 ~]) cache]` of the restated function's product, and the tables of the Nock are those
  of the restated function's new state (`sweep_step`).  The tie of `sure` of `HRS` is proved here from `ShapeLaws.drv`
  and `SureNX`.
* **`imx_step_run`**: the member step of the `%may` roll against `IMX` (the first clause of `ManySteps`,
  `BodyPill.lean`), where `N.may` is the roll's gate of the pill (`mayG` at the gate `member`).

What is left of the Nock under the `%may` clause: `HRS` (a theorem at the instance of the poke: `Shape.hrs_drv`,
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

/-! ## `gen` of the shape walk as a state of the compile -/

/-- `gen` of the shape walk: the bunt of `line-short` with `id-gen` of the walk's state. -/
def rsGen (st : RSt LS) : Gen TM := { (gen0 : Gen TM) with id := st.idg }

/-- The frame of `gen` behind `cache`: the empty `soft`, `sofp`, `sofs` of the walk's state and the shape `mi` of the member. -/
def rsFr (st : RSt LS) (mi : Rets) : Noun :=
  C (HoonMap.toNoun softCallNoun (GenSf.ofGen (rsGen st)).soft)
    (C (HoonMap.toNoun softPartNoun (GenSf.ofGen (rsGen st)).sofp) (C (HoonSet.toNoun st.sofs) mi.toNoun))

/-! ## The payload with `top` -/

theorem payT_ctx (scN lsN jhN mlN topN bN : Noun) : slot? 7 (memPayT scN lsN jhN mlN topN bN) = some compileSccContext := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_layer2 (scN lsN jhN mlN topN bN : Noun) : slot? 262143 (memPayT scN lsN jhN mlN topN bN) = some layer2 :=
  (slot_part (payT_ctx scN lsN jhN mlN topN bN) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_layer2

theorem payT_s12 (scN lsN jhN mlN topN bN : Noun) : slot? 12 (memPayT scN lsN jhN mlN topN bN) = some scN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_s26 (scN lsN jhN mlN topN bN : Noun) : slot? 26 (memPayT scN lsN jhN mlN topN bN) = some lsN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_s54 (scN lsN jhN mlN topN bN : Noun) : slot? 54 (memPayT scN lsN jhN mlN topN bN) = some jhN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_s110 (scN lsN jhN mlN topN bN : Noun) : slot? 110 (memPayT scN lsN jhN mlN topN bN) = some mlN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_s222 (scN lsN jhN mlN topN bN : Noun) : slot? 222 (memPayT scN lsN jhN mlN topN bN) = some topN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_s214 (scN codeN jetsN callsN heldN jhN mlN topN bN : Noun) :
    slot? 214 (memPayT scN (C codeN (C jetsN (C callsN heldN))) jhN mlN topN bN) = some callsN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]

theorem payT_s6846 (scN codeN callsN jhN mlN topN bN : Noun) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 6846 (memPayT scN (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) jhN mlN topN bN) =
      some (FinMap.toNoun Ring.toNoun j.cole) := by
  simp [memPayT, Frame.jetsNoun, slot?, axisPath, axisPathFuel, slotAtPath]

theorem cndT_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN topN bN : Noun) (hrun : g.drop = false) :
    fits Gen.CalleeNeed.store Gen.CalleeNeed.callee_need_context (C memBat (C (genNoun g fr) (memPayT scN lsN jhN mlN topN bN))) := by
  unfold memPayT compileSccContext genNoun
  rw [hrun]
  prove_fits

theorem ccdT_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN topN bN : Noun) (hrun : g.drop = false) :
    fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context
      (C memBat (C (genNoun g fr) (memPayT scN lsN jhN mlN topN bN))) := by
  unfold memPayT compileSccContext genNoun
  rw [hrun]
  prove_fits

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-! ## The leaf -/

/-- **The leaf of `HRS` is proved**: `+callee-need` at the door of `member` with `top`, in the shape walk. -/
theorem leafS_drv {lib : Lib} {sc : FinMap Bell Unit} {j : JX FinMap Total.Regs} {pend codeN callsN : Noun}
    (hhot : ∀ a, T.hot a = Option.none) (hS1 : (S x).1 = tapKeys sc)
    {c : KX sccs0} (hJc : InlJ T S sccs0 c) {V : Drv.Cache}
    (hleafX : ∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
      InlJ T S sccs0 c1 → needN V k = some nd →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
        (fun c' => NLeafX (StepQ T S n) lib (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f)
            (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) callsN compileSccContext
            (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) sccs0 c1 k nd c' ∧
          ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a))
    (ent : List Bell) (b : Bell) (ml top run : Drv.Tbl NeedOrd) (c1 : KX sccs0)
    (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd)
    (hMl : MlNX (S x).1 ml [] mN) (htop : ∀ a, Treap.get topF a = Drv.get top a)
    (k : Bell) (st1 : RSt LS) (cc : CacheX) (nd : NeedOrd) (mi : Rets)
    (hPM : PM T S n sccs0 c0 U x c c1 ent cc)
    (hnd : (Drv.senvOf T (S x).1 ml top (over run V)).need k = some nd) :
    ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 ent) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
      (readM fun e => (Drv.senvOf T (S x).1 ml top (over run e)).need k) st1 cc (nd, st1)
      (fun c' => ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
          (memDoorT (rsGenN st1 (Frame.cacheNoun cc) mi) (FinMap.setNoun sc)
            (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF)
            b.toNoun))) Gen.CalleeNeed.formula1 =
          some (Tone.zero (C nd.toNoun (rsGenN st1 (Frame.cacheNoun c') mi)))) := by
  have hdrop : (rsGen st1).drop = false := rfl
  have hscc : ∀ a, Treap.has sc a = true ↔ a ∈ (S x).1 := fun a => by
    rw [hS1, mem_tapKeys, ← Treap.has_iff]
  have hmlG : ∀ a ∈ (S x).1, (Treap.get mN a).map (·.need) = Drv.get ml a := fun a _ => by
    rw [hMl.1 a]
    show ((Drv.get ml a).map holdS).map (·.need) = Drv.get ml a
    cases Drv.get ml a <;> rfl
  have htopG : ∀ a ∈ (S x).1, Treap.get topF a = Drv.get top a := fun a _ => htop a
  have hfun : ∀ e : Drv.Cache, (Drv.senvOf T (S x).1 ml top (over run e)).need k =
      calleeNeedG sc mN topF (needN e) k := fun e =>
    senvOf_need_G hhot hscc hmlG htopG (over run e) k
  -- the row's leaf from the leaf handed in
  have hcc : ∀ (c1' : CacheX) (nd' : NeedOrd), PM T S n sccs0 c0 U x c c1 ent c1' → needN V k = some nd' →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 ent) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
        (readM fun e => needN e k) (rsGen st1) c1' (nd', rsGen st1)
        (fun c'' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula0 (C k.toNoun (C memBat (C (genNoun (rsGen st1)
            (C (Frame.cacheNoun c1') (rsFr st1 mi)))
            (memPayT (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
              (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun))))) Gen.CalleeNeed.formula0 =
            some (Tone.zero (C nd'.toNoun (genNoun (rsGen st1) (C (Frame.cacheNoun c'') (rsFr st1 mi)))))) := by
    intro c1' nd' hP1 hn1
    obtain ⟨h1, hpx1, hsu1, hinl1⟩ := hP1
    obtain ⟨c2, asks2, hR2, hP2, hG2, hNL, hsu2⟩ :=
      hleafX (Gen (TreapMap mugF)) (rsGen st1) k nd' ⟨c1', h1⟩ hpx1 (hinl1.inlJ hJc) hn1
    have hle := (growLaws_X (coR sccs0.rets : CacheX → Drv.Cache) T S x).leE c1' asks2 c2.1 hR2
    have hm2 : ∀ a, Treap.get c1'.nary a ≠ none → Treap.get c2.1.nary a ≠ none := fun a ha => by
      cases hg : Treap.get c1'.nary a with
      | none => exact absurd hg ha
      | some s =>
        have h3 := hle.1 a s (by
          show Drv.get (Treap.tap c1'.nary) a = some s
          rw [get_tap (M := FinMap)]; exact hg)
        have h4 : Drv.get (Treap.tap c2.1.nary) a = some s := h3
        rw [get_tap (M := FinMap)] at h4
        rw [h4]
        exact fun h => nomatch h
    refine ⟨c2.1, asks2, hR2, ⟨c2.2, hP2, fun a ha => (hsu2 a ha).trans (hsu1 a ha), hinl1.step hNL.1 hm2⟩,
      hG2, fun gul tr => ?_⟩
    have hN := hNL.2 memBat (memPayT (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0)
      (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun) (rsFr st1 mi) (rsGen st1)
      (ccdT_fits (rsGen st1) _ _ _ _ _ _ _ hdrop) hdrop (payT_layer2 _ _ _ _ _ _) (payT_s214 _ _ _ _ _ _ _ _ _)
      (payT_ctx _ _ _ _ _ _) (payT_s26 _ _ _ _ _ _) (payT_s54 _ _ _ _ _ _) (A 0) []
    rw [cndFol0_eq] at hN
    exact minkR_of_nock rpLib gul tr (nock_of_minkR hN)
  -- the row
  obtain ⟨c', asks, hR, hP, hG, hN⟩ := Gen.CalleeNeed.«s6/comp/$/callee-need».link rpLib (bat := memBat)
    (pay := memPayT (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
      (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun)
    (fr' := rsFr st1 mi) (rsGen st1) cc
    (cndT_fits (rsGen st1) _ _ _ _ _ _ _ hdrop) j.cole sc mN topF k hdrop (payT_layer2 _ _ _ _ _ _)
    (payT_s6846 _ _ _ _ _ _ _ j pend) (payT_s54 _ _ _ _ _ _) (payT_s12 _ _ _ _ _ _) (payT_s110 _ _ _ _ _ _)
    (payT_s222 _ _ _ _ _ _)
    (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 ent) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
    (growLaws_X (coR sccs0.rets : CacheX → Drv.Cache) T S x) needN V hcc hPM nd (by rw [← hfun]; exact hnd)
  refine ⟨c', asks, hR, hP, ⟨?_, fun e2 he2 => ?_⟩, hN⟩
  · have h1 := hG.1
    show ((Drv.senvOf T (S x).1 ml top (over run (viewX (coR sccs0.rets) S x c'))).need k).map
      (fun v => (v, st1)) = some (nd, st1)
    rw [hfun]
    have h2 : (calleeNeedG sc mN topF (needN (viewX (coR sccs0.rets) S x c')) k).map
        (fun v => (v, rsGen st1)) = some (nd, rsGen st1) := h1
    cases hq : calleeNeedG sc mN topF (needN (viewX (coR sccs0.rets) S x c')) k with
    | none => rw [hq] at h2; cases h2
    | some v =>
      rw [hq] at h2
      cases h2
      rfl
  · have h1 := hG.2 e2 he2
    show ((Drv.senvOf T (S x).1 ml top (over run e2)).need k).map (fun v => (v, st1)) = Option.none
    rw [hfun]
    have h2 : (calleeNeedG sc mN topF (needN e2) k).map (fun v => (v, rsGen st1)) = Option.none := h1
    cases hq : calleeNeedG sc mN topF (needN e2) k with
    | none => rfl
    | some v => rw [hq] at h2; cases h2

/-! ## The member step -/

/-- **The member step of a sweep from the links of the callees** (any mode, `keep`, `top`).  `topF` is `top` as a
map; `ent` the members that `+inlined` was entered at before. -/
theorem sweep_step_run {c : KX sccs0} {must keep : Bool} {top : Drv.Tbl NeedOrd} {V : Drv.Cache}
    (hVU : CacheLe [] V U) (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) {b : Bell} (hb : b ∈ (S x).1)
    {e : ESw} {r : SweepOut × ESw} {c1 : KX sccs0} {ent : List Bell}
    (h : sweepS T (S x).1 must keep top b V e = some r)
    {mN : FinMap Bell (Straight TM)} (hMl : MlNX (S x).1 e.1 [] mN)
    (hSide : SureNX (S x).1 e.2 (coX sccs0 c1)) (hinl : InlI T S n (S x).1 ent c.1 c1.1)
    (hPc1 : PX (coX sccs0) T S c0 U x c1) (hJ : InlJ T S sccs0 c) (hRT : RTable T S sccs0.rets)
    {L : LongB FinMap} (topF : FinMap Bell NeedOrd) (htop : ∀ a, Treap.get topF a = Drv.get top a)
    (dn kd F scN lsN crest0 : Noun) (hheld : HeldRead lsN b.toNoun (T.held b))
    (hinlM : ∀ nm, T.inl b = some nm → ∀ I : FinMap Bell Nomm, InlTab T I →
      ∃ J, inlinedX L n b (setInl c1.1 I) = some (nm, setInl c1.1 J) ∧ inlEnterO T S n I b = some J)
    (hsnd : ∀ nm, T.inl b = some nm → SndD T.code 3 nm)
    (hT1 : ∀ (cc : CacheX) (r : Nomm × CacheX), inlinedX L n b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C lsN (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hRS : HRS T S sccs0.rets x scN lsN (A 0) (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun e.1 top e.2 V)
    (hcn : ∀ (k : Bell) (st1 : RSt LS) (cc : CacheX) (nd : NeedOrd),
      PM T S n sccs0 c0 U x c c1 (ent ++ [b]) cc → ∀ mi : Rets,
      (Drv.senvOf T (S x).1 e.1 top (over e.2 V)).need k = some nd →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 (ent ++ [b])) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
        (readM fun e' => (Drv.senvOf T (S x).1 e.1 top (over e.2 e')).need k) st1 cc (nd, st1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
            (memDoorT (rsGenN st1 (Frame.cacheNoun cc) mi) scN lsN (A 0) (mapN mN)
              (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun))) Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (rsGenN st1 (Frame.cacheNoun c') mi))))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C e => sweepS T (S x).1 must keep top b C e) e c1 r
      (fun c'' => ∃ c' : KX sccs0, c'' = ⟨sureSet c'.1 b r.1.sur, c'.2⟩ ∧
        nock (C csiMemBody (C (C b.toNoun (C (modeN must) (C (flag keep) (C (mapN mN)
            (C (FinMap.toNoun NeedOrd.toNoun topF) (Frame.cacheNoun c1.1))))))
            (memCtxN dn kd F (C scN (C lsN (C (A 0) crest0))) compileSccContext))) csiMemBody =
          some (C (flag r.1.chg) (C (mapN (Treap.put mN b (holdS r.1.need)))
            (Frame.cacheNoun (sureSet c'.1 b r.1.sur)))) ∧
        MlNX (S x).1 r.2.1 [] (Treap.put mN b (holdS r.1.need)) ∧
        SureNX (S x).1 r.2.2 (coX sccs0 c'') ∧ InlI T S n (S x).1 (ent ++ [b]) c.1 c''.1) := by
  obtain ⟨hs1, hs2⟩ := id hSide
  have hVR : V.rets = sccs0.rets := rets_of_PX hPc1 hVU
  refine sweep_step (n := n) (c := c) (ent := ent ++ [b]) hVs hVR hb h hMl hSide
    (fun c' : KX sccs0 => PM T S n sccs0 c0 U x c c1 (ent ++ [b]) c'.1)
    (fun c' hP => by
      obtain ⟨hh, hpx, hsu, -⟩ := hP
      exact ⟨hpx, hsu⟩)
    (fun o c' => nock (C csiMemBody (C (C b.toNoun (C (modeN must) (C (flag keep) (C (mapN mN)
        (C (FinMap.toNoun NeedOrd.toNoun topF) (Frame.cacheNoun c1.1))))))
        (memCtxN dn kd F (C scN (C lsN (C (A 0) crest0))) compileSccContext))) csiMemBody =
      some (C (flag o.chg) (C (mapN (Treap.put mN b (holdS o.need)))
        (Frame.cacheNoun (sureSet c'.1 b o.sur))))) ?_
  intro nm hnm mi hmi rs hrs
  -- `+inlined` in front of the walk
  obtain ⟨J, hX, hE⟩ := hinlM nm hnm c1.1.rest.inl (hinl.inlTab hJ.inl)
  have hX' : inlinedX L n b c1.1 = some (nm, setInl c1.1 J) := hX
  have hi := nock_of_minkR (hT1 c1.1 _ hX' (A 0) [])
  -- the predicate of the walk at the cache that `+inlined` left
  have hP1 : PM T S n sccs0 c0 U x c c1 (ent ++ [b]) (setInl c1.1 J) :=
    ⟨c1.2, hPc1, fun _ _ => rfl, hinl.enter hE⟩
  have W0 : ShapeLaws (CacheLe (S x).1) (PX (coR sccs0.rets : CacheX → Drv.Cache) T S c0 U x)
      (viewX (coR sccs0.rets : CacheX → Drv.Cache) S x)
      (fun C => (Drv.senvOf T (S x).1 e.1 top (over e.2 C)).withMine mi) V :=
    (shapeLaws_X e.1 top e.2 (fun _ hb => hb) hVU hVs).withMine mi
  have W : ShapeLaws (CacheLe (S x).1) (PM T S n sccs0 c0 U x c c1 (ent ++ [b])) (viewX (coR sccs0.rets) S x)
      (fun C => (Drv.senvOf T (S x).1 e.1 top (over e.2 C)).withMine mi) V :=
    ⟨W0.le, fun cc hP => by
      obtain ⟨hh, hpx, -, -⟩ := hP
      exact W0.drv cc hpx⟩
  -- the tie of `sure`
  have hsur : ∀ (cc : CacheX) (k : Bell) (nd : NeedOrd), PM T S n sccs0 c0 U x c c1 (ent ++ [b]) cc →
      (Drv.senvOf T (S x).1 e.1 top (over e.2 (viewX (coR sccs0.rets) S x cc))).need k = some nd →
      (Drv.senvOf T (S x).1 e.1 top (over e.2 V)).need k = some nd →
      (Drv.senvOf T (S x).1 e.1 top (over e.2 V)).jet k = false →
      calleeSureX cc k = (Drv.senvOf T (S x).1 e.1 top (over e.2 V)).sure k := by
    intro cc k nd hP h1 h0 hj
    refine Eq.trans ?_ ((W.drv cc hP).sure k nd h1 h0 hj)
    obtain ⟨hh, -, hsu, -⟩ := hP
    show (Treap.get cc.rest.sure k).getD NeedOrd.none =
      (Drv.get (e.2 ++ (stripS (coR sccs0.rets cc) (S x).1).sure) k).getD NeedOrd.none
    rw [Total.get_append, ← get_tap (M := FinMap) cc.rest.sure k]
    by_cases hk : k ∈ (S x).1
    · rw [stripS_sure_in hk, ← hs1 k hk, ← hsu k hk]
      show (Drv.get (coR sccs0.rets cc).sure k).getD NeedOrd.none = _
      cases Drv.get (coR sccs0.rets cc).sure k <;> rfl
    · rw [stripS_sure_out hk, hs2 k hk]
      rfl
  -- the ties of `rets`
  have hcr : ∀ k ∈ nommCallees nm, ∀ cc : CacheX, PM T S n sccs0 c0 U x c c1 (ent ++ [b]) cc → ∀ rt,
      Drv.get V.rets k = some rt → Treap.get cc.rest.rets k = some rt := by
    intro k hk cc hP rt hrt
    obtain ⟨-, -, -, hin⟩ := hP
    rw [hin.rets_kid hRT hJ.good hb (retsKids_inl hnm hk), ← hVR]
    exact hrt
  have hmine : Treap.get (setInl c1.1 J).rest.rets b = some mi := by
    show Treap.get c1.1.rest.rets b = some mi
    rw [hinl.rets_mem hRT hJ.good hb, ← hVR]
    exact hmi
  obtain ⟨c', asks, hR, hP, hG, hN⟩ := hRS (PM T S n sccs0 c0 U x c c1 (ent ++ [b])) mi W
    (fun k st1 cc nd hPM hnd => hcn k st1 cc nd hPM mi hnd) hsur nm
    b hb rfl hnm (hsnd nm hnm) hcr (setInl c1.1 J) hP1 rs hrs
  obtain ⟨hs', hPX', hsure', hinl2⟩ := id hP
  refine ⟨⟨c', hs'⟩, asks, hR, hP, hG, hinl2, fun o ho => ?_⟩
  have hwas : Treap.get c'.rest.sure b = Drv.get e.2 b := by
    rw [← get_tap (M := FinMap) c'.rest.sure b, ← hs1 b hb]
    exact hsure' b hb
  have hr := nock_of_minkR (hN (A 0) [])
  rw [rsGenN_start] at hr
  have hprev : (Treap.get mN b).map (·.need) = Drv.get e.1 b := by
    rw [hMl.1 b]
    show ((Drv.get e.1 b).map holdS).map (·.need) = Drv.get e.1 b
    cases Drv.get e.1 b <;> rfl
  exact memSweep_open _ b nm (T.held b).1 (T.held b).2 must keep _ o mN topF (by rw [hprev, htop]; exact ho) (Frame.cacheNoun c1.1) c' hwas
    dn kd F scN lsN (A 0) crest0 hheld (retsRead_cache hmine) rs.1 rs.2 hrs hi hr

/-! ## The gate of the `%may` roll -/

/-- The arm `+uni-need-ord`, at its axis in the core of the driver's arms. -/
noncomputable def unoArm : Noun := (slot? 719530 compileSccContext).getD (A 0)

theorem compileSccContext_uno : slot? 719530 compileSccContext = some unoArm := by kernel_rfl

theorem unoArm_fast : FastArm unoArm := by unfold FastArm fastBunt fastBody; kernel_rfl

theorem unoFol_eq : fastBody unoArm = Gen.Inter.formula11 := by unfold fastBody; kernel_rfl

theorem uno_fits : fits Gen.Inter.store Gen.Inter.uni_need_ord_context compileSccContext := by
  unfold compileSccContext; prove_fits

/-- `(uni-need-ord a b)` on the core of the driver's arms. -/
theorem uno_run (a b : NeedOrd) :
    nock (C Gen.Inter.formula11 (C (C a.toNoun b.toNoun) compileSccContext)) Gen.Inter.formula11 =
      some (uniOrd a b).toNoun :=
  nock_of_minkR (Gen.Inter.«s6/uni-need-ord».link rpLib uno_fits a b (A 0) [])

/-- What a `%may` sweep puts into `top` for a member (`Drv.mayPut`), read from the map. -/
noncomputable def mayPutM (tm : FinMap Bell NeedOrd) (b : Bell) (new : NeedOrd) : NeedOrd :=
  match Treap.get tm b with
  | Option.none => new
  | some old => uniOrd old new

/-- **The gate of the `%may` roll** (Hoon: `=^  .. (member b %may | ~ top c)`, then `(~(put by top) b ..)`), from the run of
`member` on the empty `map-local` and the `top` so far. -/
theorem mayG_run (mb mc : Noun) (tm : FinMap Bell NeedOrd) (b : Bell) (m' : FinMap Bell (Straight TM)) (s' : Straight TM)
    (cN chgN cN' : Noun)
    (hmem : nock (C mb (C (C b.toNoun (C (A 7954797) (C (A 1) (C (A 0)
      (C (FinMap.toNoun NeedOrd.toNoun tm) cN))))) mc)) mb = some (C chgN (C (mapN m') cN')))
    (hgot : Treap.get m' b = some s') :
    mayG mb mc compileSccContext (C (FinMap.toNoun NeedOrd.toNoun tm) cN) b.toNoun =
      some (C (FinMap.toNoun NeedOrd.toNoun (Treap.put tm b (mayPutM tm b s'.need))) cN') := by
  have hl2 := compileSccContext_layer2
  have hgotN : nock (C by.got.battery (C b.toNoun (C by.battery (C (mapN m') layer2)))) by.got.battery =
      some (Straight.toNoun s') :=
    nock_of_minkR (gotByT_link rpLib Straight.toNoun m' b s' (A 0) [] hgot)
  have hgt : nock (C by.get.battery (C b.toNoun (C by.battery (C (FinMap.toNoun NeedOrd.toNoun tm) layer2))))
      by.get.battery = some (unitNoun NeedOrd.toNoun (Treap.get tm b)) :=
    nock_of_minkR (getByT_link rpLib NeedOrd.toNoun tm b (A 0) [])
  have hput : ∀ v : NeedOrd, nock (C by.put.battery (C (C b.toNoun v.toNoun) (C by.battery
      (C (FinMap.toNoun NeedOrd.toNoun tm) layer2)))) by.put.battery =
      some (FinMap.toNoun NeedOrd.toNoun (Treap.put tm b v)) := fun v =>
    nock_of_minkR (putByT_link rpLib NeedOrd.toNoun tm b v (A 0) [])
  have hs2 : slot? 2 (Straight.toNoun s') = some s'.need.toNoun := by
    simp [Straight.toNoun, slot?, axisPath, axisPathFuel, slotAtPath]
  have hu1 := compileSccContext_uno
  have hu2 := fastArm_nock unoArm_fast compileSccContext
  rw [unoFol_eq] at hu2
  have hu3 := uno_run
  unfold mayG mayLC csiMayGate mayPutM
  generalize FinMap.toNoun NeedOrd.toNoun tm = topN at *
  generalize compileSccContext = K at *
  generalize b.toNoun = bN at *
  generalize Straight.toNoun s' = sN at *
  generalize mapN m' = mN' at *
  generalize Gen.Inter.formula11 = UF at *
  cases hg : Treap.get tm b with
  | none =>
    rw [hg] at hgt
    simp [nock_exec, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at, put_arm, by.got.arm_at, got_arm,
      hmem, hgotN, hs2, hgt, hput, unitNoun, eqCode_self, eqCode]
  | some old =>
    rw [hg] at hgt
    simp [nock_exec, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at, put_arm, by.got.arm_at, got_arm,
      hmem, hgotN, hs2, hgt, hput, unitNoun, eqCode_self, eqCode, hu1, hu2, hu3]

/-- **The member step of the `%may` roll from the links of the callees** (the first clause of `ManySteps`): the member
against the empty `map-local` and the `top` so far.  `N.may` is the roll's gate of the pill (`hNmay`; `classNF` has it
by `rfl`). -/
theorem imx_step_run {N : ClassN} {W : Option Noun} {c : KX sccs0} {V : Drv.Cache}
    (hVU : CacheLe [] V U) (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none)
    {p q : List Bell} {b : Bell} (hsplit : (S x).2 ++ (S x).2 = p ++ b :: q) (hb : b ∈ (S x).1) {y y' : ESw}
    {c1 : KX sccs0}
    (h : mayOneE T (S x).1 V y b = some y') (hI : IMX T S n sccs0 N W x c p y c1)
    (hPc1 : PX (coX sccs0) T S c0 U x c1) (hJ : InlJ T S sccs0 c) (hRT : RTable T S sccs0.rets)
    {L : LongB FinMap} (dn kd F scN lsN crest0 : Noun) (hheld : HeldRead lsN b.toNoun (T.held b))
    (hNmay : N.may = mayG csiMemBody (memCtxN dn kd F (C scN (C lsN (C (A 0) crest0))) compileSccContext)
      compileSccContext)
    (hinlM : ∀ nm, T.inl b = some nm → ∀ I : FinMap Bell Nomm, InlTab T I →
      ∃ J, inlinedX L n b (setInl c1.1 I) = some (nm, setInl c1.1 J) ∧ inlEnterO T S n I b = some J)
    (hsnd : ∀ nm, T.inl b = some nm → SndD T.code 3 nm)
    (hT1 : ∀ (cc : CacheX) (r : Nomm × CacheX), inlinedX L n b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C lsN (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hRS : ∀ topF : FinMap Bell NeedOrd, HRS T S sccs0.rets x scN lsN (A 0) (mapN (Treap.empty : FinMap Bell (Straight TM)))
      (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun [] y.1 y.2 V)
    (hcn : ∀ topF : FinMap Bell NeedOrd, (∀ a, Treap.get topF a = Drv.get y.1 a) →
      ∀ (k : Bell) (st1 : RSt LS) (cc : CacheX) (nd : NeedOrd),
      PM T S n sccs0 c0 U x c c1 (p ++ [b]) cc → ∀ mi : Rets,
      (Drv.senvOf T (S x).1 [] y.1 (over y.2 V)).need k = some nd →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 (p ++ [b])) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
        (readM fun e' => (Drv.senvOf T (S x).1 [] y.1 (over y.2 e')).need k) st1 cc (nd, st1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
            (memDoorT (rsGenN st1 (Frame.cacheNoun cc) mi) scN lsN (A 0) (mapN (Treap.empty : FinMap Bell (Straight TM)))
              (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun))) Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (rsGenN st1 (Frame.cacheNoun c') mi))))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => mayOneE T (S x).1 C y b) y c1 y' (IMX T S n sccs0 N W x c (p ++ [b]) y') := by
  obtain ⟨topN, ⟨tm, htm, rfl⟩, hin, ⟨hSd, hinl⟩, a0, hpre, hW⟩ := hI
  have h' : (sweepS T (S x).1 false false y.1 b V ([], y.2)).map
      (fun r => (Drv.put y.1 b (Drv.mayPut y.1 b r.1.need), r.2.2)) = some y' := h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
  have hMl0 : MlNX (S x).1 [] [] (Treap.empty : FinMap Bell (Straight TM)) :=
    ⟨fun a => Treap.get_empty a, fun a s hs => (by cases hs), fun a ha => (by cases ha)⟩
  have core := sweep_step_run (c := c) (must := false) (keep := false) (top := y.1) (e := ([], y.2)) hVU hVs hb hr
    hMl0 hSd hinl hPc1 hJ hRT tm htm dn kd F scN lsN crest0 hheld hinlM hsnd hT1 (hRS tm) (hcn tm htm)
  refine ((core.map (fun r => (Drv.put y.1 b (Drv.mayPut y.1 b r.1.need), r.2.2))).pre
    (fun y' : ESw => (([], y'.2) : ESw))).run ?_
  rintro c'' - ⟨c', rfl, hNK, -, hS', hinl'⟩
  have hput : mayPutM tm b r.1.need = Drv.mayPut y.1 b r.1.need := by
    unfold mayPutM Drv.mayPut
    rw [htm b]
    rfl
  refine ⟨_, ⟨Treap.put tm b (mayPutM tm b r.1.need), fun a => ?_, rfl⟩, fun a ha => ?_, ⟨hS', hinl'⟩, a0, ?_, hW⟩
  · show _ = if b = a then some (Drv.mayPut y.1 b r.1.need) else Drv.get y.1 a
    rw [Treap.get_put, hput, htm a]
    by_cases e : a = b
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  · have ha' : (if b = a then some (Drv.mayPut y.1 b r.1.need) else Drv.get y.1 a).isSome = true := ha
    by_cases e : b = a
    · exact e ▸ hb
    · rw [ite_eq_right e] at ha'
      exact hin a ha'
  rw [rollB_snoc _ p b a0 _ hpre, hNmay]
  have hNK' : nock (C csiMemBody (C (C b.toNoun (C (A 7954797) (C (A 1) (C (A 0)
      (C (FinMap.toNoun NeedOrd.toNoun tm) (Frame.cacheNoun c1.1))))))
      (memCtxN dn kd F (C scN (C lsN (C (A 0) crest0))) compileSccContext))) csiMemBody =
      some (C (flag r.1.chg) (C (mapN (Treap.put (Treap.empty : FinMap Bell (Straight TM)) b (holdS r.1.need)))
        (Frame.cacheNoun (sureSet c'.1 b r.1.sur)))) := by
    have e0 : mapN (Treap.empty : FinMap Bell (Straight TM)) = A 0 := FinMap.toNoun_empty _
    have h := hNK
    rw [e0] at h
    exact h
  exact mayG_run _ _ tm b _ (holdS r.1.need) _ _ _ hNK' (by rw [Treap.get_put, ite_eq_left rfl])

end Step

end Formalization.Link
