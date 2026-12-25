import proofs.Link.Compile.LeafDoor
import proofs.Link.Compile.MayNock
import proofs.Link.Compile.BodyMany
import proofs.Link.Compile.InlinedX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `BodyLink` on the pill, from the callee links and the member steps of the fixed point

`BodyLink` (`Root.lean`) is `BodyOne` at every bell `x` that the root reaches by asks (`bodyLink_iff`).  At the
instance of the poke the class of `x` is in `sccs.cache` (`sccsHitX`), and it is alone or not:

* a class alone: `bodyOne_alone_door` (`LeafDoor.lean`), from the callee links T1 to T5 of `member` at `%done`;
* a class with several members: `bodyOne_many` (`BodyMany.lean`) at the six functions `classNF` of the pill, whose
  equations `ClassLaws` hold with no hypothesis (`classNF_laws`, `MayNock.lean`), from the three member steps
  (**`ManySteps`**: `member` at `%may`, the gate of a sweep with `member` at `%must`, `member` at `%done`
  with `keep` `&`), which are the theorems `manyMay_drv`, `manySw_drv`, `manyFin_drv` of `ManyParts.lean`,
  `ManySw.lean`, `ManyFin.lean`.

Here:

* **`t1_drv`**: T1 (`+inlined` on the model `inlinedX`) is proved at the core of the driver's arms, by
  `Gen.Inlined.inlinedX_link` (`proofs/Link/Compile/InlinedX.lean`): the formula and the context by the kernel.
* **`ManySteps`**, **`bodyOne_many_pill`**: `BodyOne` at a class that is not alone, on the pill's formula.
* **`HT3P`**, **`HT4P`**, **`HT5P`**: the callee texts T3 (`+coerce-lazy`), T4 (`+soft-done`), T5 (`+to-straight`)
  at the door of `member` of a class `scN`, as `bodyOne_alone_door` takes them.
* **`bodyLink_drv`**: `BodyLink` at the instance of the poke, from T2 to T5 at every class that the root reaches and
  `ManySteps` at every such class that is not alone.
-/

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

/-! ## T1 at the core of the driver's arms -/

theorem inlFol_eq : inlFol = Gen.Inlined.formula7 := by unfold inlFol fastBody; kernel_rfl

/-- The core of the driver's arms fits what the bell of `+inlined` knows of the context of its gate. -/
theorem inl_fits : fits Gen.Inlined.store Gen.Inlined.inlined_context compileSccContext := by unfold compileSccContext; prove_fits

/-- **T1 is proved at the pill**: the gate of `+inlined` on the sample `[bell [code jets calls] ~ cache]` of the
bridge returns the noun of the model's `inlinedX`. -/
theorem t1_drv (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) (n : Nat) (b : Bell) (cc : CacheX)
    (r : Nomm × CacheX) (h : inlinedX L n b cc = some r) (gul : Noun) (tr : Trace) :
    minkR rpLib gul tr (C inlFol (C (C b.toNoun (C (C (Frame.codeNoun j.flags L.code)
      (C (Frame.jetsNoun j pend) (callsNoun L))) (C (A 0) (Frame.cacheNoun cc)))) compileSccContext)) inlFol =
      some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))) := by
  rw [inlFol_eq]
  exact Gen.Inlined.inlinedX_link rpLib inl_fits L j.flags j.cole compileSccContext_layer1 compileSccContext_layer2
    (by simp only [Frame.jetsNoun, slotLit]) n b cc r h gul tr

/-! ## The callee texts at the door of `member` -/

/-- **T3** (`+coerce-lazy`) at the door of `member` of the class `scN`. -/
def HT3P (scN lsN : Noun) : Prop :=
  ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS)
    (g : GenSf TM) (cN : Noun), g.g.drop = false →
    ∀ r, coerceLazyLS ned less o laz g = some r → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C clFol (C (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
        (memDoorK (genSfNoun g cN (A 0)) scN lsN (A 0) (mapN mN) b.toNoun))) clFol =
        some (Tone.zero (genSfNoun r.2 cN (A 0)))

/-- **T4** (`+soft-done`) at the door of `member` of the class `scN`, at a gen whose soft calls hold nouns of rings
(`SoftRing g`, `SoftRingDef.lean`; `+soft-emit` copies the ring `u.rin.s` where the model writes `ringOfNoun` of it,
so without `SoftRing g` the text is false at a hand-built gen).  The callers supply it: `softRing_done`
(`SoftRingRun.lean`) in `memDone_open` and `memDoneP_open`.  A theorem: `ht4_drv` (`MemT4.lean`). -/
def HT4P (scN lsN : Noun) : Prop :=
  ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (g : GenSf TM) (cN : Noun), g.g.drop = false → SoftRing g →
    ∀ g', softDone softEmit TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (memDoorK (genSfNoun g cN (A 0)) scN lsN (A 0) (mapN mN) b.toNoun) sdFol =
        some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (A 0))))

/-- **T5** (`+to-straight`) at the door of `member` of the class `scN`.  The antecedent `g.drop = false`: the bell of
the gate knows the mode of `gen` (`%run`), as the bell of `+add-ops` does; both callers hold it by theorem
(`memDone_open`, `memDoneP_open`).  A theorem: `ht5_drv` (`MemT5.lean`). -/
def HT5P (scN lsN : Noun) : Prop :=
  ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (g : Gen TM) (fr : Noun) (ned : Need) (o : Nat), g.drop = false →
    ∀ s, toStraightF g.cond g.blocks ned o = some s → ∀ (gul : Noun) (tr : Trace),
      minkR rpLib gul tr (C tsFol (C (C (A 1954047342) (C (C (C (needNoun ned) (A 0)) (A 0)) (C (A 0) (A o))))
        (memDoorK (genNoun g fr) scN lsN (A 0) (mapN mN) b.toNoun))) tsFol =
        some (Tone.zero (Straight.toNoun s))

/-! ## The member steps of a class that is not alone -/

/-- **The three member steps of the compile of a class that is not alone**, in the form of
`bodyOne_many`: under what `BodyOne` gives of the entry cache `c`, the driving cache `V` and the leaf, the
`%may` roll steps from `IMX` to `IMX`, the roll of a sweep from `ISX` to `ISX`, the roll of `final &` from `IFX`
to `IFX`.  `N c` is the six functions of the Nock at the entry cache `c`, `fin` the formula of
`+compile-scc-in`. -/
def ManySteps (lib : Lib) (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat)
    (sccs0 : FinMap Bell (FinMap Bell Unit)) (c0 U : Drv.Cache) (x : Bell) (sc : FinMap Bell Unit)
    (N : KX sccs0 → ClassN) (fin lsN jhN outC fcc callsN : Noun) (D : Noun → Prop) (J : KX sccs0 → Prop) : Prop :=
  ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
    (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
    ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
    (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
    (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
      J c1 → needN V k = some nd →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
        (fun c' => NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0 c1 k nd c' ∧
          ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
    (∀ p b q, (S x).2 = p ++ b :: q → ∀ y y' c1, mayOneE T (S x).1 V y b = some y' →
      PX (coX sccs0) T S c0 U x c1 →
      IMX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
        fin) x c p y c1 →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C y => mayOneE T (S x).1 C y b) y c1 y'
        (IMX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
          outC)) fin) x c (p ++ [b]) y')) ∧
    (∀ (top : Drv.Tbl NeedOrd) (e0 : ESw) p b q, (S x).2 = p ++ b :: q → ∀ y y' c1,
      sweepOneE T (S x).1 top V y b = some y' → PX (coX sccs0) T S c0 U x c1 →
      ISX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
        fin) x c top e0 p y c1 →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C y => sweepOneE T (S x).1 top C y b) y c1 y'
        (ISX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
          outC)) fin) x c top e0 (p ++ [b]) y')) ∧
    (∀ p b q, (S x).1 = p ++ b :: q → ∀ y y' c1, finalOneE T (S x).1 true V y b = some y' →
      PX (coX sccs0) T S c0 U x c1 →
      IFX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
        fin) x c true p y c1 →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C y => finalOneE T (S x).1 true C y b) y c1 y'
        (IFX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
          outC)) fin) x c true (p ++ [b]) y'))

section ManyPill

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : FinMap Bell (FinMap Bell Unit)}
  {c0 U : Drv.Cache} {x : Bell}

/-- **`BodyOne` at a class that is not alone, with the equations of the passes proved on the pill's formula**: what
is left is the three member steps (`ManySteps` at the six functions `classNF` of the pill).  The ties to the
state: `hT` (the table's `calls` is the state's), `hS2` (the second order of the class is the model of `order`). -/
theorem bodyOne_many_pill {lib : Lib} {jhN fcc codeN jetsN : Noun} {D : Noun → Prop}
    {sc : FinMap Bell Unit} {L : LongB FinMap} {J : KX sccs0 → Prop}
    (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (hsc : Treap.get sccs0 x = some sc) (hmem : x ∈ tapKeys sc) (hS1 : (S x).1 = tapKeys sc)
    (hS2 : (S x).2 = (orderM T (tapKeys sc)).getD [])
    (hal : ¬ Drv.alone T (S x).1 = true)
    (hst : ManySteps lib T S n sccs0 c0 U x sc
      (fun c => classNF L T sc codeN jetsN jhN compileSccContext c.1 ((orderM T (tapKeys sc)).getD []))
      Gen.CompileScc.formula3 (C codeN (C jetsN (callsNoun L))) jhN compileSccContext fcc (callsNoun L) D J) :
    BodyOne (coX sccs0) T S c0 U x J
      (NSccX (StepQ T S n) lib Gen.CompileScc.formula3 (C codeN (C jetsN (callsNoun L))) jhN compileSccContext sccs0)
      (NLeafX (StepQ T S n) lib fcc D (callsNoun L) compileSccContext (C codeN (C jetsN (callsNoun L))) jhN sccs0) := by
  have hord : ∀ b, b ∈ (S x).2 ↔ b ∈ (S x).1 := by
    intro b
    obtain ⟨o, ho, h⟩ := orderM_ret T (tapKeys sc)
    rw [hS2, hS1, ho]
    exact h b
  refine bodyOne_many hsc hmem hS1 hord hal
    (fun c => classNF L T sc codeN jetsN jhN compileSccContext c.1 ((orderM T (tapKeys sc)).getD [])) (fun c hPc => ?_)
    (fun c hP hJ hs V hVU hVn hVs hleaf => (hst c hP hJ hs V hVU hVn hVs hleaf).1)
    (fun c hP hJ hs V hVU hVn hVs hleaf => (hst c hP hJ hs V hVU hVn hVs hleaf).2.1)
    (fun c hP hJ hs V hVU hVn hVs hleaf => (hst c hP hJ hs V hVU hVn hVs hleaf).2.2)
  have hx : Treap.get c.1.nary x = none := (get_tap c.1.nary x).symm.trans (hPc.2 x (hS1 ▸ hmem))
  have hmiss : ((tapKeys sc).all fun p => Treap.has c.1.nary p) = false :=
    List.all_eq_false.mpr ⟨x, hmem, by simp [Treap.has, hx]⟩
  rw [hS1, hS2]
  exact classNF_laws L T hT sc codeN jetsN jhN c.1 hmiss

end ManyPill

/-! ## `BodyLink` at the instance of the poke -/

/-- **`BodyLink` on the pill**, at the instance of the poke: from the callee links T2 to T5 of `member` at every
class that the root reaches (T1 is proved, `t1_drv`; the leaf is proved, `hLeaf_drv`) and the three member steps at every class that is not
alone.  `hfl`: a bell with code has flags; `hfc`: the root has code. -/
theorem bodyLink_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : FinMap Bell (FinMap Bell Unit)} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm} {func : Bell}
    {c0 U : Drv.Cache}
    (hB : InvB lib L) (hfl : FlagsOK L.code j.flags) (hfc : ∃ e, Treap.get L.code func = some e)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code sccs0)
    (hscc : ∀ a, Treap.has scc a = true ↔ CReach L.code func a ∧ CReach L.code a func)
    (hinl : InlInv L j inl) (hkey : Treap.get sccs0 func = some scc)
    (hring : ∀ (b : Bell) (u : Noun), Treap.get j.cole b = some u → (ringOfNoun u).toNoun = u)
    (hT2 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach L.code func x → Treap.get sccs0 x = some sc →
      ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache),
      HT2 (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc) x (FinMap.setNoun sc)
        (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))) (A 0) (mapN mN) b.toNoun
        ml run V)
    (hT3 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach L.code func x → Treap.get sccs0 x = some sc → HT3P (FinMap.setNoun sc)
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))))
    (hT4 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach L.code func x → Treap.get sccs0 x = some sc → HT4P (FinMap.setNoun sc)
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))))
    (hT5 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach L.code func x → Treap.get sccs0 x = some sc → HT5P (FinMap.setNoun sc)
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))))
    (hMany : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach L.code func x → Treap.get sccs0 x = some sc →
      x ∈ tapKeys sc → (ordX sccFuelX L j sccs0 scc x).1 = tapKeys sc →
      ¬ Drv.alone (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc x).1 = true →
      ManySteps lib (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc)
        ((Treap.tap L.code).length + 1) sccs0 c0 U x sc
        (fun c => classNF L (tabX sccFuelX L j sccs0 scc inl) sc (Frame.codeNoun j.flags L.code)
          (Frame.jetsNoun j pend) (A 0) compileSccContext c.1
          ((orderM (tabX sccFuelX L j sccs0 scc inl) (tapKeys sc)).getD []))
        Gen.CompileScc.formula3 (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))) (A 0) compileSccContext
        (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f) (callsNoun L)
        (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) (InlJ (tabX sccFuelX L j sccs0 scc inl) sccs0)) :
    BodyLink (coX sccs0) (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc) c0 U func
      (InlJ (tabX sccFuelX L j sccs0 scc inl) sccs0)
      (NSccX (StepQ (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc)
        ((Treap.tap L.code).length + 1)) lib Gen.CompileScc.formula3
        (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))) (A 0) compileSccContext sccs0)
      (NLeafX (StepQ (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc)
        ((Treap.tap L.code).length + 1)) lib
        (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f) (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context)
        (callsNoun L) compileSccContext
        (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))) (A 0) sccs0) := by
  refine (bodyLink_iff _ _ _ _ _ _ _ _ _).mpr fun x hx => ?_
  have hcx : CReach L.code func x := askReachX_creach hB hcov hin hS hscc hinl hx
  obtain ⟨sc, hsc, hS1, hmem⟩ := sccsHitX (j := j) hS hscc hkey hcx
  by_cases hal : Drv.alone (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc x).1 = true
  · exact bodyOne_alone_door hB hfl hfc hcov hin hS hscc hinl hkey hcx hsc hmem hS1 hal hring
      (fun b cc r h => t1_drv L j pend _ b cc r h) (hT2 x sc hcx hsc) (hT3 x sc hcx hsc) (hT4 x sc hcx hsc) (hT5 x sc hcx hsc)
  · have hS2 : (ordX sccFuelX L j sccs0 scc x).2 =
        (orderM (tabX sccFuelX L j sccs0 scc inl) (tapKeys sc)).getD [] := by
      show (orderM (tab0X L j) (sccX sccFuelX L sccs0 scc x)).getD [] = _
      rw [show sccX sccFuelX L sccs0 scc x = tapKeys sc from hS1]
      rfl
    exact bodyOne_many_pill (tabX_calls sccFuelX L j sccs0 scc inl) hsc hmem hS1 hS2 hal
      (hMany x sc hcx hsc hmem hS1 hal)

end Formalization.Link
