import proofs.Link.Compile.AloneClose
import proofs.Link.Compile.MemRows
import proofs.generated.Link.CompileScc.SecondFact

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The leaf of T2 at the door of `member`: `HLeaf` is a theorem

**`hLeaf_drv`**: `HLeaf` (`AloneClose.lean`) at the formula of `+callee-compiled` of table `CompileScc` and the context
that its bell knows (`fcc := st.env «s6/comp/$/callee-compiled/$».row.f`, `D := fits st callee_compiled_context`:
the two values at which `compileScc_pill` has its `HBody`).  It is the row of `+callee-need` of table `CalleeNeed`
(`«s6/comp/$/callee-need».link`) at the door of `member`:

* the context of the door fits what the bells of `+callee-need` and of `+callee-compiled` know (`cnd_fits`,
  `ccd_fits`, by `prove_fits`);
* the row's reads of the payload: `jets-hot` (axis 54) and `top` (222) are `~`, `scc` (12) is the set of the
  class, `map-local` (110) the map of straights, `call.cole.jets.long-ska` (6846) the map of the state bridge;
* the model's read is the row's (`envOf_need_G`, with `MlNX` for `map-local`);
* the row's leaf is the leaf handed in (`NLeafX`), whose formula is the row's (`cndFol0_eq`, by the kernel), read
  at the library `rpLib` (`nock_of_minkR`, `minkR_of_nock`); `PM` is kept over it (`InlI.step`).

**`bodyOne_alone_door`** is `bodyOne_alone_drv` at those two values with `hleaf` proved: the Nock-side premises left
are T1 .. T5. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The formulas and the contexts -/

theorem cndFol0_eq : Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f = Gen.CalleeNeed.formula0 := by
  rw [Gen.CompileScc.callee_compiled_formula]; kernel_rfl

set_option maxRecDepth 100000 in
theorem cnd_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.CalleeNeed.store Gen.CalleeNeed.callee_need_context (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

set_option maxRecDepth 100000 in
theorem ccd_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

/-! ## The reads of the payload -/

theorem memPay_s12 (scN lsN jhN mlN bN : Noun) : slot? 12 (memPay scN lsN jhN mlN bN) = some scN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem memPay_s26 (scN lsN jhN mlN bN : Noun) : slot? 26 (memPay scN lsN jhN mlN bN) = some lsN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem memPay_s54 (scN lsN jhN mlN bN : Noun) : slot? 54 (memPay scN lsN jhN mlN bN) = some jhN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem memPay_s110 (scN lsN jhN mlN bN : Noun) : slot? 110 (memPay scN lsN jhN mlN bN) = some mlN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem memPay_s222 (scN lsN jhN mlN topN bN : Noun) :
    slot? 222 (C compGate (C (C scN (C lsN (C jhN (C mlN (C topN bN))))) compileSccContext)) = some topN := by
  simp [slot?, axisPath, axisPathFuel, slotAtPath]

theorem memPay_s214 (scN codeN jetsN callsN heldN jhN mlN bN : Noun) :
    slot? 214 (memPay scN (C codeN (C jetsN (C callsN heldN))) jhN mlN bN) = some callsN := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem memPay_s6846 (scN codeN callsN jhN mlN bN : Noun) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 6846 (memPay scN (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) jhN mlN bN) =
      some (FinMap.toNoun Ring.toNoun j.cole) := by
  simp [memPay, Frame.jetsNoun, slot?, axisPath, axisPathFuel, slotAtPath]

/-! ## The leaf -/

/-- **`HLeaf` at the pill's formula of `+callee-compiled` and the context of its bell.** -/
theorem hLeaf_drv {lib : Lib} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat}
    {sccs0 : KC} {c0 U : Drv.Cache} {x : Bell} {sc : FinMap Bell Unit}
    {j : JX FinMap Total.Regs} {pend codeN callsN : Noun} :
    HLeaf lib T S n sccs0 c0 U x (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f)
      (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) sc j pend codeN callsN := by
  intro hhot hS1 c hPc hJc V hVU hVn hVs hleafX p b y c1 mN hb hMl k g1 cc nd hdrop hPM mi hnd
  obtain ⟨g, soft, sofp⟩ := g1
  -- the model's read is the row's
  have hscc : ∀ a, Treap.has sc a = true ↔ a ∈ (S x).1 := fun a => by
    rw [hS1, mem_tapKeys, ← Treap.has_iff]
  have hmlG : ∀ a ∈ (S x).1, (Treap.get mN a).map (·.need) = Drv.get y.1 a := fun a _ => by
    rw [hMl.1 a]
    cases hs : Drv.get y.2.1 a with
    | some s => rw [hMl.2.1 a s hs]; rfl
    | none => cases Drv.get y.1 a <;> rfl
  have htopG : ∀ a ∈ (S x).1, Treap.get (Treap.empty : FinMap Bell NeedOrd) a = Drv.get [] a := fun a _ =>
    Treap.get_empty a
  have hfun : ∀ e : Drv.Cache, (Drv.envOf T (S x).1 y.1 [] (over y.2.2 e)).need k =
      calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN e) k := fun e =>
    envOf_need_G hhot hscc hmlG htopG (over y.2.2 e) k
  -- the row's leaf from the leaf handed in
  have hcc : ∀ (c1' : CacheX) (nd' : NeedOrd), PM T S n sccs0 c0 U x c c1 (p ++ [b]) c1' → needN V k = some nd' →
      ArmGrow (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 (p ++ [b])) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
        (readM fun e => needN e k) g c1' (nd', g)
        (fun c'' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula0 (C k.toNoun (C memBat (C (genNoun g (C (Frame.cacheNoun c1')
            (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) mi.toNoun)))))
            (memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
              b.toNoun))))) Gen.CalleeNeed.formula0 =
            some (Tone.zero (C nd'.toNoun (genNoun g (C (Frame.cacheNoun c'')
              (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) mi.toNoun)))))))) := by
    intro c1' nd' hP1 hn1
    obtain ⟨h1, hpx1, hsu1, hinl1⟩ := hP1
    obtain ⟨c2, asks2, hR2, hP2, hG2, hNL, hsu2⟩ :=
      hleafX (Gen (TreapMap mugF)) g k nd' ⟨c1', h1⟩ hpx1 (hinl1.inlJ hJc) hn1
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
    have hN := hNL.2 memBat (memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0)
      (mapN mN) b.toNoun) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) mi.toNoun))) g
      (ccd_fits g _ _ _ _ _ _ hdrop) hdrop (pay_layer2 _ _ _ _ _) (memPay_s214 _ _ _ _ _ _ _ _) (memPay_ctx _ _ _ _ _)
      (memPay_s26 _ _ _ _ _) (memPay_s54 _ _ _ _ _) (A 0) []
    rw [cndFol0_eq] at hN
    exact minkR_of_nock rpLib gul tr (nock_of_minkR hN)
  -- the row
  obtain ⟨c', asks, hR, hP, hG, hN⟩ := Gen.CalleeNeed.«s6/comp/$/callee-need».link rpLib (bat := memBat)
    (pay := memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) b.toNoun)
    (fr' := C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) mi.toNoun))) g cc
    (cnd_fits g _ _ _ _ _ _ hdrop) j.cole sc mN (Treap.empty : FinMap Bell NeedOrd) k hdrop (pay_layer2 _ _ _ _ _)
    (memPay_s6846 _ _ _ _ _ _ j pend) (memPay_s54 _ _ _ _ _) (memPay_s12 _ _ _ _ _) (memPay_s110 _ _ _ _ _)
    (by rw [State.toNoun_empty]; exact memPay_s222 _ _ _ _ _ _)
    (RX (coR sccs0.rets) T S x) (PM T S n sccs0 c0 U x c c1 (p ++ [b])) (viewX (coR sccs0.rets) S x) (BX (coR sccs0.rets) S x)
    (growLaws_X (coR sccs0.rets : CacheX → Drv.Cache) T S x) needN V hcc hPM nd (by rw [← hfun]; exact hnd)
  refine ⟨c', asks, hR, hP, ⟨?_, fun e2 he2 => ?_⟩, hN⟩
  · have h1 := hG.1
    show ((Drv.envOf T (S x).1 y.1 [] (over y.2.2 (viewX (coR sccs0.rets) S x c'))).need k).map
      (fun v => (v, (⟨g, soft, sofp⟩ : GenSf TM))) = some (nd, ⟨g, soft, sofp⟩)
    rw [hfun]
    have h2 : (calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN (viewX (coR sccs0.rets) S x c')) k).map
        (fun v => (v, g)) = some (nd, g) := h1
    cases hq : calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN (viewX (coR sccs0.rets) S x c')) k with
    | none => rw [hq] at h2; cases h2
    | some v =>
      rw [hq] at h2
      cases h2
      rfl
  · have h1 := hG.2 e2 he2
    show ((Drv.envOf T (S x).1 y.1 [] (over y.2.2 e2)).need k).map
      (fun v => (v, (⟨g, soft, sofp⟩ : GenSf TM))) = Option.none
    rw [hfun]
    have h2 : (calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN e2) k).map
        (fun v => (v, g)) = Option.none := h1
    cases hq : calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN e2) k with
    | none => rfl
    | some v => rw [hq] at h2; cases h2

/-! ## The head -/

/-- **`BodyOne` at a class alone, on the pill, from the five callee links** (`bodyOne_alone_drv` at the formula
and the context of `+callee-compiled` that `compileScc_pill` has, with the leaf proved by `hLeaf_drv`). -/
theorem bodyOne_alone_door {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : KC} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm} {func : Bell}
    {c0 U : Drv.Cache} {x : Bell} {sc : FinMap Bell Unit}
    (hB : InvB lib L) (hfc : ∃ e, Treap.get L.code func = some e)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs0.sccs)
    (hscc : ∀ a, Treap.has scc a = true ↔ CReach L.code func a ∧ CReach L.code a func)
    (hinl : InlInv L j inl) (hkey : Treap.get sccs0.sccs func = some scc) (hx : CReach L.code func x)
    (hsc : Treap.get sccs0.sccs x = some sc) (hmem : x ∈ tapKeys sc)
    (hS1 : (ordX sccFuelX L j sccs0.sccs scc x).1 = tapKeys sc)
    (hal : Drv.alone (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc x).1 = true)
    (hRT : RTable (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets)
    (hrets : RetsSccIs (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
      ((Treap.tap L.code).length + 1) sccs0.sccs compileSccContext
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) sc)
    (hT1 : ∀ (b : Bell) (cc : CacheX) (r : Nomm × CacheX),
      inlinedX L ((Treap.tap L.code).length + 1) b cc = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C inlFol (C (C b.toNoun (C (C (Frame.codeNoun L.code)
        (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
        some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (hT2 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache),
      RunGateText (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0.rets x (FinMap.setNoun sc)
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) b.toNoun
        ml run V)
    (hT3 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS)
      (g : GenSf TM) (cN : Noun) (mi : Rets), g.g.drop = false →
      ∀ r, coerceLazyLS ned less o laz g = some r → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C clFol (C (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
          (memDoorK (genSfNoun g cN (C (A 0) mi.toNoun)) (FinMap.setNoun sc)
            (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
            b.toNoun))) clFol =
          some (Tone.zero (genSfNoun r.2 cN (C (A 0) mi.toNoun))))
    (hT4 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (g : GenSf TM) (cN : Noun) (mi : Rets), g.g.drop = false →
      ∀ g', softDone (softEmit mi) TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (memDoorK (genSfNoun g cN (C (A 0) mi.toNoun)) (FinMap.setNoun sc)
          (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) b.toNoun)
          sdFol =
          some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (C (A 0) mi.toNoun)))))
    (hT5 : ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (g : Gen TM) (fr : Noun) (ned : Need) (o : Nat), g.drop = false →
      ∀ s, toStraightF g.cond g.blocks ned o = some s → ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C tsFol (C (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0)) (C (A 0) (A o))))
          (memDoorK (genNoun g fr) (FinMap.setNoun sc)
            (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
            b.toNoun))) tsFol =
          some (Tone.zero (Straight.toNoun s))) :
    BodyOne (coX sccs0) (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) c0 U x
      (InlJ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc) sccs0)
      (NSccX (StepQ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1)) lib Gen.CompileScc.formula3
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) compileSccContext sccs0)
      (NLeafX (StepQ (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1)) lib
        (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f) (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context)
        (callsNoun L) compileSccContext
        (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) sccs0) :=
  bodyOne_alone_drv hB hfc hcov hin hS hscc hinl hkey hx hsc hmem hS1 hal hRT hrets hT1 hT2 hLeaf_drv hT3 hT4 hT5

end Formalization.Link
