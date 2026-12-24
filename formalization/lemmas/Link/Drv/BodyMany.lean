import lemmas.Link.Drv.BodyAlone
import lemmas.Link.Drv.ClassIx

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `BodyOne` at a class with several members, from the member steps and `ClassLaws` (track DRV, run seven)

A class that is not alone (Hoon 3655, the second branch) is compiled by the `%may` roll over the DFS order, the
sweep loop, and the final pass at `keep` `&` (3715 to 3762).  Here the Nock's steps BETWEEN the member steps are
proved from the invariants of `BodyInv.lean` and the equations `ClassLaws` (which `MayNock.lean` has of the
pill's formula with no hypothesis, `classNF_laws`):

* **`imx_start`** (`g2`): at the entry the `%may` roll has done nothing, and the whole is `mayK` of the roll
  (`ClassLaws.may`).
* **`imx_end`** (`g3`): behind the `%may` roll the Nock is at the head of the loop: `top` is the needs of the
  entries (`ClassLaws.top`), `st` is `[| 0 0 ~ ~]`, `map-local` is the bunt.
* **`ihx_roll`** (`g4`): one turn of the loop is the roll of a sweep (`ClassLaws.loop`).
* **`isx_final`** (`g5`): behind a sweep that compiled no member, the Nock is in the roll of `final &` at the
  sweep's START (`swK` at `any` `|`).
* **`isx_loop`** (`g6`): behind a sweep that compiled a member, the Nock is at the head of the loop again
  (`swK` at `any` `&`).
* `g7` is `ifx_end` (`BodyAlone.lean`) at `keep` `&`.
* **`bodyOne_many`**: `BodyOne` at a class that is not alone, from the three member steps in the form of
  `armGrowK_many` (`hM`: `member` at `%may`; `hS`: the gate of a sweep, `member` at `%must`; `hF`: `member` at
  `%done` with `keep` `&`; none proved here) and `ClassLaws`.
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

/-- A roll that has been to every member: the whole is the Nock behind the roll, on the accumulator. -/
theorem rollAt_full {W : Option Noun} {step : Noun → Noun → Option Noun} {K : Noun → Option Noun}
    {all : List Bell} {acc : Noun} (h : RollAt W step K all all acc) : W = K acc := by
  obtain ⟨a0, h1, h2⟩ := h
  rw [h2, h1]
  rfl

theorem mapN_empty : mapN (Treap.empty : FinMap Bell (Straight TM)) = A 0 := FinMap.toNoun_empty _

section Many

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : FinMap Bell (FinMap Bell Unit)}
  {c0 U : Drv.Cache} {x : Bell}

/-- **`g2`**: at the entry of a class that is not alone the `%may` roll has done nothing. -/
theorem imx_start {N : ClassN} {W : Option Noun} {c : KX sccs0}
    (hmay : W = (rollB N.may (S x).2 (C (A 0) (Frame.cacheNoun c.1))).bind N.mayK)
    (hsure : ∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) :
    IMX T S n sccs0 N W x c [] ([], []) c := by
  refine ⟨Treap.empty, ⟨fun a => ?_, fun a s h => (nomatch h), fun a h => (nomatch h)⟩,
    ⟨⟨hsure, fun _ _ => rfl⟩, rfl, fun b h => h, [], ?_, rfl⟩,
    C (A 0) (Frame.cacheNoun c.1), ?_, hmay⟩
  · exact Treap.get_empty a
  · intro b
    constructor
    · intro h
      exact nomatch h
    · rintro (h | h)
      · exact nomatch h
      · exact absurd h.2 h.1
  · rw [mapN_empty]
    rfl

/-- **`g3`**: behind the `%may` roll, the head of the loop (Hoon 3720 to 3724). -/
theorem imx_end {N : ClassN} {W : Option Noun} {c : KX sccs0}
    (htop : ∀ m : FinMap Bell (Straight TM), ∃ tm : FinMap Bell NeedOrd,
      (∀ a, Treap.get tm a = (Treap.get m a).map (·.need)) ∧
      N.top (mapN m) = some (FinMap.toNoun NeedOrd.toNoun tm))
    (m : ESw) (c1 : KX sccs0) (h : IMX T S n sccs0 N W x c (S x).2 m c1) :
    IHX T S n sccs0 N W x c m.1 ⟨false, 0, 0, [], []⟩ ([], m.2) c1 := by
  obtain ⟨mN, hml, hside, hroll⟩ := h
  obtain ⟨tm, htm, htN⟩ := htop mN
  have hW := rollAt_full hroll
  refine ⟨Treap.empty, mapN mN, FinMap.toNoun NeedOrd.toNoun tm, C (A 1) (C (A 0) (C (A 0) (C (A 0) (A 0)))), 0,
    ⟨fun a => Treap.get_empty a, fun a s h => (nomatch h), fun a h => (nomatch h)⟩, hside,
    ⟨tm, fun a => ?_, rfl⟩,
    ⟨Treap.empty, Treap.empty, fun a => Treap.get_empty a, fun a => Treap.get_empty a, ?_⟩, ?_⟩
  · rw [htm a, hml.1 a]
    show ((Drv.get m.1 a).map holdS).map (·.need) = Drv.get m.1 a
    cases Drv.get m.1 a <;> rfl
  · have e : FinMap.toNoun (fun n : Nat => A n) (Treap.empty : FinMap Bell Nat) = A 0 := FinMap.toNoun_empty _
    rw [e]
    rfl
  · rw [hW, mapN_empty]
    show (N.top (mapN mN)).bind _ = _
    rw [htN]
    rfl

/-- **`g4`**: one turn of the loop is the roll of a sweep (Hoon 3729, 3730). -/
theorem ihx_roll {N : ClassN} {W : Option Noun} {c : KX sccs0}
    (hloop : ∀ mayN topN stN mN cN k,
      N.loop mayN topN stN mN cN k =
        (rollB (N.sw mayN topN) (S x).2 (C stN (C mN cN))).bind (N.swK (S x).1 mayN topN mN cN k))
    (top : Drv.Tbl NeedOrd) (st : Drv.Tick) (e : ESw) (c1 : KX sccs0)
    (h : IHX T S n sccs0 N W x c top st e c1) : ISX T S n sccs0 N W x c top e [] (st, e) c1 := by
  obtain ⟨mN, mayN, topN, stN, k, hml, hside, htop, htick, hW⟩ := h
  exact ⟨mN, mN, mayN, topN, stN, k, c1, hml, hml, hside, htop, htick, fun _ => ⟨rfl, rfl, rfl⟩,
    C stN (C (mapN mN) (Frame.cacheNoun c1.1)), rfl, hW.trans (hloop mayN topN stN (mapN mN) _ k)⟩

/-- `swK` behind a sweep that compiled no member: `final &` at the start's map and cache (Hoon 3756, 3757). -/
theorem swK_none (N : ClassN) (scc : List Bell) (mayN topN m0 c0 : Noun) (k : Nat) (st m c : Noun) :
    N.swK scc mayN topN m0 c0 k (C (C (A 1) st) (C m c)) = (rollB (N.fin true) scc (C m0 c0)).bind N.finK := by
  simp [ClassN.swK]

/-- `swK` behind a sweep that compiled a member: the loop again (Hoon 3758 to 3762). -/
theorem swK_some (N : ClassN) (scc : List Bell) (mayN topN m0 c0 : Noun) (k : Nat) (st m c : Noun) :
    N.swK scc mayN topN m0 c0 k (C (C (A 0) st) (C m c)) = N.loop mayN topN (C (A 1) st) m c (k + 1) := by
  simp [ClassN.swK]

/-- **`g5`**: behind a sweep that compiled no member, the roll of `final &` at the sweep's start. -/
theorem isx_final {N : ClassN} {W : Option Noun} {c : KX sccs0}
    (top : Drv.Tbl NeedOrd) (e0 : ESw) (r : Drv.Tick × ESw) (c1 : KX sccs0)
    (h : ISX T S n sccs0 N W x c top e0 (S x).2 r c1) (hany : r.1.any = false) :
    IFX T S n sccs0 N W x c true [] (e0.1, [], e0.2) c1 := by
  obtain ⟨mN, m0, mayN, topN, stN, k, cs, hml, hml0, hside, htop, ⟨ran, chg, hran, hchg, hst⟩, hsame, hroll⟩ := h
  obtain ⟨e1, e2, e3⟩ := hsame hany
  have hW := rollAt_full hroll
  subst e1 e2
  rw [hst, hany] at hW
  refine ⟨mN, hml0, fun a => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun h => (nomatch h), ?_,
    C (mapN mN) (Frame.cacheNoun c1.1), rfl, hW.trans (swK_none N _ _ _ _ _ _ _ _ _)⟩
  show SideI T S n sccs0 x c ((S x).2 ++ []) e0.2 c1
  rw [List.append_nil, ← e3]
  exact hside

/-- **`g6`**: behind a sweep that compiled a member, the head of the loop. -/
theorem isx_loop {N : ClassN} {W : Option Noun} {c : KX sccs0}
    (top : Drv.Tbl NeedOrd) (e0 : ESw) (r : Drv.Tick × ESw) (c1 : KX sccs0)
    (h : ISX T S n sccs0 N W x c top e0 (S x).2 r c1) (hany : r.1.any = true) :
    IHX T S n sccs0 N W x c top { r.1 with any := false } r.2 c1 := by
  obtain ⟨mN, m0, mayN, topN, stN, k, cs, hml, hml0, hside, htop, ⟨ran, chg, hran, hchg, hst⟩, hsame, hroll⟩ := h
  have hW := rollAt_full hroll
  rw [hst, hany] at hW
  exact ⟨mN, mayN, topN, _, k + 1, hml, hside, htop, ⟨ran, chg, hran, hchg, rfl⟩,
    hW.trans (swK_some N _ _ _ _ _ _ _ _ _)⟩

/-- **`BodyOne` at a class that is not alone**, from the member steps (`hM`: `member` at `%may` in the `%may`
roll; `hS`: the gate of a sweep, with `member` at `%must`; `hF`: `member` at `%done` with `keep` `&`; each in the
form of `armGrowK_many`, under the hypotheses that `BodyOne` gives of the entry cache, the driving cache and the
leaf) and the equations of the passes. -/
theorem bodyOne_many {lib : Lib} {fin lsN jhN outC fcc callsN : Noun} {D : Noun → Prop} {sc : FinMap Bell Unit}
    (hsc : Treap.get sccs0 x = some sc) (hmem : x ∈ tapKeys sc) (hS1 : (S x).1 = tapKeys sc)
    (hord : ∀ b, b ∈ (S x).2 ↔ b ∈ (S x).1)
    (hal : ¬ Drv.alone T (S x).1 = true) (N : KX sccs0 → ClassN) {J : KX sccs0 → Prop}
    (hlaws : ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c →
      ClassLaws (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC)) fin)
        (Frame.cacheNoun c.1) (Drv.alone T (S x).1) (S x).1 (S x).2)
    (hM : ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
      (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
      ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
        J c1 → needN V k = some nd →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0 c1 k nd c' ∧
            ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
      ∀ p b q, (S x).2 = p ++ b :: q → ∀ y y' c1, mayOneE T (S x).1 V y b = some y' →
        PX (coX sccs0) T S c0 U x c1 →
        IMX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
          fin) x c p y c1 →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C y => mayOneE T (S x).1 C y b) y c1 y'
          (IMX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
            outC)) fin) x c (p ++ [b]) y'))
    (hS : ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
      (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
      ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
        J c1 → needN V k = some nd →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0 c1 k nd c' ∧
            ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
      ∀ (top : Drv.Tbl NeedOrd) (e0 : ESw) p b q, (S x).2 = p ++ b :: q → ∀ y y' c1,
        sweepOneE T (S x).1 top V y b = some y' → PX (coX sccs0) T S c0 U x c1 →
        ISX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
          fin) x c top e0 p y c1 →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C y => sweepOneE T (S x).1 top C y b) y c1 y'
          (ISX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
            outC)) fin) x c top e0 (p ++ [b]) y'))
    (hF : ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
      (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
      ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
        J c1 → needN V k = some nd →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0 c1 k nd c' ∧
            ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
      ∀ p b q, (S x).1 = p ++ b :: q → ∀ y y' c1, finalOneE T (S x).1 true V y b = some y' →
        PX (coX sccs0) T S c0 U x c1 →
        IFX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
          fin) x c true p y c1 →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C y => finalOneE T (S x).1 true C y b) y c1 y'
          (IFX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
            outC)) fin) x c true (p ++ [b]) y')) :
    BodyOne (coX sccs0) T S c0 U x J (NSccX (StepQ T S n) lib fin lsN jhN outC sccs0)
      (NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0) := by
  intro c hPc hJc hsure V fuel r hr hVU hVn hVs hleaf
  have hL := hlaws c hPc
  have hfalse : Drv.alone T (S x).1 = false := by
    cases h : Drv.alone T (S x).1 with
    | false => rfl
    | true => exact absurd h hal
  exact armGrowK_many (growLaws_X (coX sccs0) T S x) (fun b hb => hb) (fun b hb => (hord b).mp hb) V fuel hal
    (IMX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
      fin) x c)
    (IHX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
      fin) x c)
    (ISX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
      fin) x c)
    (IFX T S n sccs0 (N c) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
      fin) x c true)
    (fun r c' => ∃ c'', NSccX (StepQ T S n) lib fin lsN jhN outC sccs0 c x c'' ∧
      Reads (coX sccs0 c'') (classEnd (viewX (coX sccs0) S x c') r))
    (hM c hPc hJc hsure V hVU hVn hVs hleaf)
    (hS c hPc hJc hsure V hVU hVn hVs hleaf)
    (hF c hPc hJc hsure V hVU hVn hVs hleaf)
    (fun m c1 _ hI => imx_end hL.top m c1 hI)
    (fun top st e c1 _ hI => ihx_roll hL.loop top st e c1 hI)
    (fun top e0 r c1 _ hI ha => isx_final top e0 r c1 hI ha)
    (fun top e0 r c1 _ hI ha => isx_loop top e0 r c1 hI ha)
    (fun y c1 _ hI => ifx_end hsc hmem hS1 hL.finK hPc.2 (keep := true)
      (fun b => ⟨fun h => (List.mem_append.mp h).elim (fun h1 => (hord b).mp h1) id,
        fun h => List.mem_append_right _ h⟩) y c1 hI)
    r c hr hPc (imx_start (hL.may hfalse) hsure)

end Many

end Formalization.Link

#print axioms Formalization.Link.imx_start
#print axioms Formalization.Link.imx_end
#print axioms Formalization.Link.ihx_roll
#print axioms Formalization.Link.isx_final
#print axioms Formalization.Link.isx_loop
#print axioms Formalization.Link.bodyOne_many
