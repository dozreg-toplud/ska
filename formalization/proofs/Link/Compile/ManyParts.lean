import proofs.Link.Compile.SweepRun
import proofs.Link.Compile.BodyPill

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The three member steps of a class that is not alone, one by one

`ManySteps` (`BodyPill.lean`) is three member steps under one context (the entry cache `c` of the class with `PX`
and `J`, the driving cache `V`, the leaf that `BodyOne` hands in).  Here the context is `ManyAt`, and the three
clauses are `MayStep` (the `%may` roll, against `IMX`), `SwStep` (the roll of a sweep, `member` at `%must`,
against `ISX`) and `FinStep` (the roll of `final &`, against `IFX`); `manySteps_of` puts them together.

**`manyMay_drv`: the `%may` clause is a THEOREM at the instance of the poke**, from the text `HRS` of the gate of
`+run-shape` at the door of `member` (`ShapeGate.lean`; a theorem at the instance of the poke: `Shape.hrs_drv`,
`proofs/Link/RunShape/RunShapeDrv.lean`): T1 is proved (`inlinedText_drv`), the leaf is proved (`leafS_drv`), the Nock of
`member` at `%may` is run on the pill's formula (`memSweep_run`, `memSweep_open`), the rows of `+laze-may`,
`+bake-need-ord`, `+sure-of`, `+meet-sure`, `+msg-need-ord-kept` are wired at the pill's core (`MemSweep.lean`). -/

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

/-- **The context of a member step of a class that is not alone** (the binders of `ManySteps`): the entry cache
`c` with `PX` and `J`, the cache `cR` behind `+rets-scc`, no sure need of a member in it, the driving cache `V`, the leaf of `BodyOne`. -/
def ManyAt (lib : Lib) (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat)
    (sccs0 : KC) (c0 U : Drv.Cache) (x : Bell)
    (lsN jhN outC fcc callsN : Noun) (D : Noun → Prop) (J : KX sccs0 → Prop)
    (K : KX sccs0 → KX sccs0 → Drv.Cache → Prop) : Prop :=
  ∀ c cR : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
    (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
    ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
    (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
    (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
      J c1 → needN V k = some nd →
      ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
        (fun c' => NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0 c1 k nd c' ∧
          ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
    K c cR V

/-- **The member step of the `%may` roll**: from `IMX` to `IMX`. -/
def MayStep (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (sccs0 : KC)
    (c0 U : Drv.Cache) (x : Bell) (N : ClassN) (W : Option Noun) (c : KX sccs0) (V : Drv.Cache) : Prop :=
  ∀ p b q, (S x).2 ++ (S x).2 = p ++ b :: q → ∀ y y' c1, mayOneE T (S x).1 V y b = some y' →
    PX (coX sccs0) T S c0 U x c1 → IMX T S n sccs0 N W x c p y c1 →
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => mayOneE T (S x).1 C y b) y c1 y' (IMX T S n sccs0 N W x c (p ++ [b]) y')

/-- **The member step of the roll of a sweep** (proved by `manySw_drv`; `member` at `%must` behind the gate of the
sweep's roll):
from `ISX` to `ISX`. -/
def SwStep (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (sccs0 : KC)
    (c0 U : Drv.Cache) (x : Bell) (N : ClassN) (W : Option Noun) (c : KX sccs0) (V : Drv.Cache) : Prop :=
  ∀ (top : Drv.Tbl NeedOrd) (e0 : ESw) p b q, (S x).2 = p ++ b :: q → ∀ y y' c1,
    sweepOneE T (S x).1 top V y b = some y' → PX (coX sccs0) T S c0 U x c1 →
    ISX T S n sccs0 N W x c top e0 p y c1 →
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => sweepOneE T (S x).1 top C y b) y c1 y' (ISX T S n sccs0 N W x c top e0 (p ++ [b]) y')

/-- **The member step of the roll of `final &`** (proved by `manyFin_drv`): from `IFX` to `IFX`. -/
def FinStep (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (sccs0 : KC)
    (c0 U : Drv.Cache) (x : Bell) (N : ClassN) (W : Option Noun) (c : KX sccs0) (V : Drv.Cache) : Prop :=
  ∀ p b q, (S x).1 = p ++ b :: q → ∀ y y' c1, finalOneE T (S x).1 true V y b = some y' →
    PX (coX sccs0) T S c0 U x c1 → IFX T S n sccs0 N W x c true p y c1 →
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => finalOneE T (S x).1 true C y b) y c1 y' (IFX T S n sccs0 N W x c true (p ++ [b]) y')

/-- The whole Nock of `+compile-scc-in` on the class `sc` at the entry cache `c` (the `W` of the invariants). -/
noncomputable def manyW (fin : Noun) (sc : FinMap Bell Unit) (lsN jhN outC : Noun)
    {sccs0 : KC} (c : KX sccs0) : Option Noun :=
  nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC)) fin

/-- **`ManySteps` from its three clauses.** -/
theorem manySteps_of {lib : Lib} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat}
    {sccs0 : KC} {c0 U : Drv.Cache} {x : Bell} {sc : FinMap Bell Unit}
    {N : KX sccs0 → ClassN} {fin lsN jhN outC fcc callsN : Noun} {D : Noun → Prop} {J : KX sccs0 → Prop}
    (h1 : ManyAt lib T S n sccs0 c0 U x lsN jhN outC fcc callsN D J
      (fun c cR V => MayStep T S n sccs0 c0 U x (N cR) (manyW fin sc lsN jhN outC c) c V))
    (h2 : ManyAt lib T S n sccs0 c0 U x lsN jhN outC fcc callsN D J
      (fun c cR V => SwStep T S n sccs0 c0 U x (N cR) (manyW fin sc lsN jhN outC c) c V))
    (h3 : ManyAt lib T S n sccs0 c0 U x lsN jhN outC fcc callsN D J
      (fun c cR V => FinStep T S n sccs0 c0 U x (N cR) (manyW fin sc lsN jhN outC c) c V)) :
    ManySteps lib T S n sccs0 c0 U x sc N fin lsN jhN outC fcc callsN D J :=
  fun c cR hP hJ hs V hVU hVn hVs hleaf =>
    ⟨h1 c cR hP hJ hs V hVU hVn hVs hleaf, h2 c cR hP hJ hs V hVU hVn hVs hleaf, h3 c cR hP hJ hs V hVU hVn hVs hleaf⟩

/-- **The `%may` clause of `ManySteps` at the instance of the poke, from `HRS`.** -/
theorem manyMay_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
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
      (fun c cR V => MayStep (tabX sccFuelX L j sccs0.sccs scc inl) (ordX sccFuelX L j sccs0.sccs scc)
        ((Treap.tap L.code).length + 1) sccs0 c0 U x
        (classNF L (tabX sccFuelX L j sccs0.sccs scc inl) sc (Frame.codeNoun L.code)
          (Frame.jetsNoun j pend) (FinMap.toNoun Frame.heldNoun j.held) (A 0) compileSccContext cR.1
          ((orderM (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc)).getD []))
        (manyW Gen.CompileScc.formula3 sc (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
          (A 0) compileSccContext c) c V) := by
  intro c cR hPc hJc hsure V hVU hVn hVs hleafX p b q hsplit y y' c1 hmay hPc1 hI
  have hs : SccIs L.code (sccX sccFuelX L sccs0.sccs scc) := sccT_is (sccX_sccT sccFuelX_ok hS hin hscc)
  have hb2 : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).2 := by
    have h : b ∈ ((ordX sccFuelX L j sccs0.sccs scc) x).2 ++ ((ordX sccFuelX L j sccs0.sccs scc) x).2 := by
      rw [hsplit]
      exact List.mem_append_right _ List.mem_cons_self
    exact (List.mem_append.mp h).elim id id
  have hb : b ∈ (ordX sccFuelX L j sccs0.sccs scc x).1 := (sccOrd_mem _ _ x b).mp hb2
  have hcb : CReach L.code func b := hx.trans ((hs.1 x b).mp hb).1
  have hsnd : ∀ nm, (tabX sccFuelX L j sccs0.sccs scc inl).inl b = some nm →
      SndD (tabX sccFuelX L j sccs0.sccs scc inl).code 3 nm := by
    intro nm hnm
    obtain ⟨e, he⟩ := creach_code hin hx hfc
    exact sndD_member (QRet.tabOK_tabX hB sccFuelX sccs0.sccs scc inl)
      (membersX hB hcov hin hS hscc hinl (b := x) (by rw [he]; rfl)) hb2 hnm
  refine imx_step_run hVU hVs hsplit hb hmay hI hPc1 hJc hRT (L := L)
    (flag (Drv.alone (tabX sccFuelX L j sccs0.sccs scc inl) (tapKeys sc))) (jugN (kidsJ L sc)) Gen.CompileScc.formula3
    (FinMap.setNoun sc) (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held))))
    (Frame.cacheNoun cR.1) (heldRead_long _ _ _ j.held b) rfl ?_ hsnd (inlinedText_drv L j pend _ b)
    (fun topF => hRS b (Treap.empty : FinMap Bell (Straight TM)) topF [] y.1 y.2 V)
    (fun topF htop k st1 cc nd hPM mi hnd =>
      leafS_drv (RunSpec.Drv.tabX_hot sccFuelX L j sccs0.sccs scc inl) hS1 hJc hleafX (p ++ [b]) b [] y.1 y.2 c1
        (Treap.empty : FinMap Bell (Straight TM)) topF
        ⟨fun a => Treap.get_empty a, fun a s hs => (by cases hs), fun a ha => (by cases ha)⟩ htop k st1 cc nd mi hPM hnd)
  intro nm hnm I hI'
  obtain ⟨J, h1, h2, -⟩ := inlinedX_closing hcov hin hS hscc hinl hkey c1.1 c1.2 hcb hnm I hI'
  exact ⟨J, h1, h2⟩

end Formalization.Link
