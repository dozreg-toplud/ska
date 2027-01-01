import proofs.Link.Compile.BodyInv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `BodyLink` at a class alone, from the member step and the equations of the passes

A class alone (`Drv.alone`, Hoon 4135: one member that does not call itself) is compiled by the final pass at
`keep` `|` from the empty tables (3742).  Here the Nock's steps around the roll of `final` are proved from the
invariant `IFX` (`BodyInv.lean`) and the equations `ClassLaws`:

* **`ifx_start`** (`g1` of `armGrowK_alone`): at the entry the roll of `final` has done nothing, and the whole is
  `finK` of the roll (`halone`: the equation `ClassLaws.alone`, asked at the entry cache only).
* **`ifx_end`** (`g7`): behind the last member the Nock returns `[m c'']` (`NSccX`, with `StepQ` from the entry
  cache), and `c''` reads as `classEnd` of the restated function's product.
* **`bodyOne_alone`**: `BodyOne` at a class alone, from the member step of the final pass (`hF`: the Nock of
  `member` at `%done`, `ifx_step_run` of `MemRun.lean`) and the two equations of the passes
  that a class alone uses (`halone` at the caches with `PX` only, which hold no member in
  `nary.cache`, and `hfinK`; both are theorems of the pill's formula in `ClassNock.lean`).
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

theorem or_ne_none_right {α : Type} (a b : Option α) (h : b ≠ none) : a.or b ≠ none := by
  cases a with
  | none => exact h
  | some v => exact fun e => by cases e

section Alone

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-- **`g1`**: at the entry of a class alone the roll of `final` has done nothing. -/
theorem ifx_start {N : ClassN} {W : Option Noun} {c c1 : KX sccs0} (hin : InlI T S n (S x).1 [] c.1 c1.1)
    (halone : W = (rollB (N.fin false) (S x).1 (C (A 0) (Frame.cacheNoun c1.1))).bind N.finK)
    (hsure : ∀ a ∈ (S x).1, Drv.get (coX sccs0 c1).sure a = Option.none) :
    IFX T S n sccs0 N W x c false [] ([], [], []) c1 := by
  refine ⟨Treap.empty, ⟨fun a => ?_, fun a s h => (nomatch h), fun a h => (nomatch h)⟩,
    fun a => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ a h => (nomatch h),
    ⟨⟨hsure, fun _ _ => rfl⟩, hin⟩, C (A 0) (Frame.cacheNoun c1.1), ?_, halone⟩
  · exact Treap.get_empty a
  · have e : mapN (Treap.empty : FinMap Bell (Straight TM)) = A 0 := FinMap.toNoun_empty _
    rw [e]
    rfl

/-- **`g7`**: behind the last member of the roll of `final`, the Nock of `+compile-scc-in` has returned, and
the cache it returned reads as `classEnd` of the restated function's product. -/
theorem ifx_end {lib : Lib} {fin lsN jhN outC : Noun} {sc : FinMap Bell Unit}
    (hsc : Treap.get sccs0.sccs x = some sc) (hmem : x ∈ tapKeys sc) (hS1 : (S x).1 = tapKeys sc)
    {N : ClassN} {c : KX sccs0}
    (hfinK : ∀ (m : FinMap Bell (Straight TM)) (c : CacheX), ∃ n' : FinMap Bell (Straight TM),
      (∀ a, Treap.get n' a = (Treap.get m a).or (Treap.get c.nary a)) ∧
      N.finK (C (mapN m) (Frame.cacheNoun c)) = some (C (mapN m) (Frame.cacheNoun { c with nary := n' })))
    (hPc : ∀ a ∈ (S x).1, Drv.get (coX sccs0 c).nary a = Option.none)
    {keep : Bool} (hent : ∀ b, b ∈ (if keep then (S x).2 ++ (S x).1 else (S x).1) ↔ b ∈ (S x).1)
    (y : EFin) (c1 : KX sccs0)
    (h : IFX T S n sccs0 N (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
      fin) x c keep (S x).1 y c1) :
    ∃ c'', NSccX (StepQ T S n) lib fin lsN jhN outC sccs0 c x c'' ∧
      Reads (coX sccs0 c'') (classEnd (viewX (coX sccs0) S x c1) (y.2.1, y.2.2)) := by
  obtain ⟨mN, ⟨hm1, hm2, hm3⟩, hkeys, -, ⟨⟨hs1, hs2⟩, hmono, hgrow, hrst, bs, hbs, hfold⟩, a0, hpre, hW⟩ := h
  obtain ⟨n', hn', hfk⟩ := hfinK mN c1.1
  rw [hpre] at hW
  have hW' : nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC)) fin =
      some (C (mapN mN) (Frame.cacheNoun { c1.1 with nary := n' })) := hW.trans hfk
  -- what the map holds
  have hin : ∀ a, a ∈ (S x).1 → ∃ s, Drv.get y.2.1 a = some s ∧ Treap.get mN a = some s := fun a ha => by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((hkeys a).mpr ha)
    refine ⟨s, hs, ?_⟩
    rw [hm1 a, hs]
  have hout : ∀ a, a ∉ (S x).1 → Drv.get y.2.1 a = Option.none ∧ Treap.get mN a = none := fun a ha => by
    have h1 : Drv.get y.2.1 a = Option.none := by
      cases hg : Drv.get y.2.1 a with
      | none => rfl
      | some s => exact absurd ((hkeys a).mp (by rw [hg]; rfl)) ha
    have h2 : Drv.get y.1 a = Option.none := by
      cases hg : Drv.get y.1 a with
      | none => rfl
      | some s => exact absurd (hm3 a (by rw [hg]; rfl)) ha
    refine ⟨h1, ?_⟩
    rw [hm1 a, h1, h2]
    rfl
  -- the bells with a new straight are the members and those that had one before the members' were written
  have hnew : ∀ b, (b ∈ (S x).1 ∨ (Treap.get c1.1.nary b ≠ none ∧ Treap.get c.1.nary b = none)) ↔
      (Treap.get n' b ≠ none ∧ Treap.get c.1.nary b = none) := fun b => by
    rw [hn' b]
    constructor
    · rintro (hb | ⟨h1, h2⟩)
      · obtain ⟨s, -, hs⟩ := hin b hb
        refine ⟨(by rw [hs]; exact fun e => by cases e), ?_⟩
        exact (get_tap c.1.nary b).symm.trans (hPc b hb)
      · exact ⟨or_ne_none_right _ _ h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hb : b ∈ (S x).1
      · exact Or.inl hb
      · rw [(hout b hb).2] at h1
        exact Or.inr ⟨h1, h2⟩
  refine ⟨⟨{ c1.1 with nary := n' }, c1.2⟩, ⟨sc, mN, hsc, hmem, fun a => ?_,
    ⟨hmono, hrst.congr hnew, bs, fun b => ?_, hfold⟩,
    fun gul tr => minkR_of_nock lib gul tr hW'⟩, fun k => ⟨?_, ?_⟩, rfl⟩
  · -- `SccMapOf`
    show Treap.get mN a = if a ∈ tapKeys sc then Treap.get n' a else none
    rw [← hS1]
    by_cases ha : a ∈ (S x).1
    · obtain ⟨s, -, hs⟩ := hin a ha
      rw [ite_eq_left ha, hn' a, hs]
      rfl
    · rw [ite_eq_right ha]
      exact (hout a ha).2
  · -- the bells entered are the bells with a new straight
    show b ∈ bs ↔ ((Treap.get n' b ≠ none ∧ Treap.get c.1.nary b = none) ∨
      (Treap.get c1.1.rest.rets b ≠ none ∧ Treap.get c.1.rest.rets b = none))
    rw [hbs b, hent b, ← hnew b, or_assoc]
  · -- `nary`
    show Drv.get (Treap.tap n') k = Drv.get (y.2.1 ++ Treap.tap c1.1.nary) k
    rw [get_tap, Total.get_append, get_tap, hn' k]
    by_cases hk : k ∈ (S x).1
    · obtain ⟨s, hs1', hs2'⟩ := hin k hk
      rw [hs1', hs2']
    · rw [(hout k hk).1, (hout k hk).2]
  · -- `sure`
    show Drv.get (coX sccs0 c1).sure k =
      Drv.get (y.2.2 ++ (stripS (coX sccs0 c1) (S x).1).sure) k
    rw [Total.get_append]
    by_cases hk : k ∈ (S x).1
    · rw [stripS_sure_in hk, ← hs1 k hk]
      cases Drv.get (coX sccs0 c1).sure k <;> rfl
    · rw [stripS_sure_out hk, hs2 k hk]
      rfl

/-- A growing statement from a cache with the same view. -/
theorem armGrowK_from {k : KC} {c c1 : KX k} (hv : coX k c1 = coX k c) {σ ρ : Type}
    {M : Drv.Cache → σ → Option ρ} {g : σ} {r : ρ} {run : KX k → Prop} {P : KX k → Prop}
    (h : ArmGrowK (RX (coX k) T S x) P (viewX (coX k) S x) (BX (coX k) S x) M g c1 r run) :
    ArmGrowK (RX (coX k) T S x) P (viewX (coX k) S x) (BX (coX k) S x) M g c r run := by
  obtain ⟨c', a, hR, h⟩ := h
  refine ⟨c', a, ?_, h⟩
  have e : viewX (coX k) S x c1 = viewX (coX k) S x c := by unfold viewX; rw [hv]
  unfold RX at hR ⊢
  rw [← e]
  exact hR

/-- `PX` from a cache with the same view. -/
theorem PX.from {k : KC} {c c1 : KX k} (hv : coX k c1 = coX k c) (h : PX (coX k) T S c0 U x c) :
    PX (coX k) T S c0 U x c1 := by
  have e : viewX (coX k) S x c1 = viewX (coX k) S x c := by unfold viewX; rw [hv]
  unfold PX at h ⊢
  rw [e, hv]
  exact h

/-- **`BodyOne` at a class alone**, from the member step of the final pass (`hF`, in the form of
`armGrowK_alone`, under the hypotheses that `BodyOne` gives of the entry cache, the driving cache and the leaf)
and the equations of the passes. -/
theorem bodyOne_alone {lib : Lib} {fin lsN jhN outC fcc callsN : Noun} {D : Noun → Prop} {sc : FinMap Bell Unit}
    (hsc : Treap.get sccs0.sccs x = some sc) (hmem : x ∈ tapKeys sc) (hS1 : (S x).1 = tapKeys sc)
    (hal : Drv.alone T (S x).1 = true) (N : KX sccs0 → ClassN) {J : KX sccs0 → Prop}
    (halone : ∀ c : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
      ∃ c1 : KX sccs0, coX sccs0 c1 = coX sccs0 c ∧ InlI T S n (S x).1 [] c.1 c1.1 ∧
        nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC)) fin =
          (rollB ((N c1).fin false) (S x).1 (C (A 0) (Frame.cacheNoun c1.1))).bind (N c1).finK)
    (hfinK : ∀ (c : KX sccs0) (m : FinMap Bell (Straight TM)) (c' : CacheX), ∃ n' : FinMap Bell (Straight TM),
      (∀ a, Treap.get n' a = (Treap.get m a).or (Treap.get c'.nary a)) ∧
      (N c).finK (C (mapN m) (Frame.cacheNoun c')) = some (C (mapN m) (Frame.cacheNoun { c' with nary := n' })))
    (hF : ∀ c cR : KX sccs0, PX (coX sccs0) T S c0 U x c → J c →
      (∀ a ∈ (S x).1, Drv.get (coX sccs0 c).sure a = Option.none) →
      ∀ V : Drv.Cache, CacheLe [] V U → (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
      (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : KX sccs0), PX (coX sccs0) T S c0 U x c1 →
        J c1 → needN V k = some nd →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
          (fun c' => NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0 c1 k nd c' ∧
            ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)) →
      ∀ p b q, (S x).1 = p ++ b :: q → ∀ y y' c1, finalOneE T (S x).1 false V y b = some y' →
        PX (coX sccs0) T S c0 U x c1 →
        IFX T S n sccs0 (N cR) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
          fin) x c false p y c1 →
        ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
          (fun C y => finalOneE T (S x).1 false C y b) y c1 y'
          (IFX T S n sccs0 (N cR) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1))))
            outC)) fin) x c false (p ++ [b]) y')) :
    BodyOne (coX sccs0) T S c0 U x J (NSccX (StepQ T S n) lib fin lsN jhN outC sccs0)
      (NLeafX (StepQ T S n) lib fcc D callsN outC lsN jhN sccs0) := by
  intro c hPc hJc hsure V fuel r hr hVU hVn hVs hleaf
  obtain ⟨cR, hv, hin, hW⟩ := halone c hPc hJc
  refine armGrowK_from hv (armGrowK_alone (growLaws_X (coX sccs0) T S x) (fun b hb => hb) V fuel hal
    (IFX T S n sccs0 (N cR) (nock (C fin (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c.1)))) outC))
      fin) x c false)
    (fun r c' => ∃ c'', NSccX (StepQ T S n) lib fin lsN jhN outC sccs0 c x c'' ∧
      Reads (coX sccs0 c'') (classEnd (viewX (coX sccs0) S x c') r))
    (hF c cR hPc hJc hsure V hVU hVn hVs hleaf)
    (fun y c1 _ hI => ifx_end hsc hmem hS1 (hfinK cR) hPc.2 (keep := false) (fun b => Iff.rfl) y c1 hI)
    r cR hr (hPc.from hv) (ifx_start hin hW (by rw [hv]; exact hsure)))

end Alone

end Formalization.Link
