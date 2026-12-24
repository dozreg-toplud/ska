import lemmas.Link.Drv.MemStep
import lemmas.Link.Drv.FixNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The member step of a sweep against the invariants (track DRV, run eight)

The twin of `ifx_step` (`MemStep.lean`) for `member` outside `%done`.

* **`sweep_step`**: the step of the twin `sweepS` (any mode, `keep`, `top`), from the link of the shape walk in
  ONE form (`hrun`: an `ArmGrow` of `runShape` under the driver's shape environment, from the cache `c1`, with the
  Nock's side `NK o c'` said of the product `o` of the model's `memberSweep` and of the walk's cache `c'`).  Behind
  it the witness cache is `sureSet c' b o.sur`, whose view is the view of `c'`; the new map `put mN b [o.need 0 ~]`
  is `MlNX` of the twin's new `map-local`, `sure.cache` is `SureNX` of the twin's new running sure needs, and
  `InlI` is the walk's.
* **`imx_step`**: the member step of the `%may` roll with the invariant `IMX`: `NK` is the equation of the roll's
  gate `N.may` on `[m cache(c1)]` and `b`.

No Nock is run here.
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

/-- `InlI` reads of the members entered only which bells they are. -/
theorem InlI.ent_congr {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {ent ent' : List Bell}
    {c c' : CacheX} (h : InlI T S n ent c c') (he : ∀ a, a ∈ ent ↔ a ∈ ent') : InlI T S n ent' c c' := by
  obtain ⟨hm, hg, bs, hbs, f⟩ := h
  exact ⟨hm, hg, bs, fun a => by rw [hbs a, he a], f⟩

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : FinMap Bell (FinMap Bell Unit)}
  {c0 U : Drv.Cache} {x : Bell}

/-- **The member step of a sweep on the twin's state, with the Nock's tables.** -/
theorem sweep_step {c : KX sccs0} {must keep : Bool} {top : Drv.Tbl NeedOrd} {V : Drv.Cache}
    (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) {b : Bell} (hb : b ∈ (S x).1)
    {e : ESw} {r : SweepOut × ESw} {c1 : KX sccs0} {ent : List Bell}
    (h : sweepS T (S x).1 must keep top b V e = some r)
    {mN : FinMap Bell (Straight TM)} (hMl : MlNX (S x).1 e.1 [] mN)
    (hSide : SureNX (S x).1 e.2 (coX sccs0 c1))
    (P' : KX sccs0 → Prop)
    (hP' : ∀ c', P' c' → PX (coX sccs0) T S c0 U x c' ∧
      ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)
    (NK : SweepOut → KX sccs0 → Prop)
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T (S x).1 e.1 top (over e.2 V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow (RX (coX sccs0) T S x) P' (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C => runShape (S := LS) (Drv.senvOf T (S x).1 e.1 top (over e.2 C)) Option.none nm GoalS.done)
        rsSt0 c1 rs
        (fun c' => InlI T S n ent c.1 c'.1 ∧
          ∀ o, memberSweep (Drv.senvOf T (S x).1 e.1 top (over e.2 V)) b nm must keep (Drv.get e.2 b)
              (Drv.get e.1 b) ((Drv.get top b).getD NeedOrd.none) = some o → NK o c')) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C e => sweepS T (S x).1 must keep top b C e) e c1 r
      (fun c'' => ∃ c' : KX sccs0, c'' = ⟨sureSet c'.1 b r.1.sur, c'.2⟩ ∧ NK r.1 c' ∧
        MlNX (S x).1 r.2.1 [] (Treap.put mN b (holdS r.1.need)) ∧
        SureNX (S x).1 r.2.2 (coX sccs0 c'') ∧ InlI T S n ent c.1 c''.1) := by
  obtain ⟨hm1, hm2, hm3⟩ := hMl
  obtain ⟨hs1, hs2⟩ := hSide
  obtain ⟨c', asks, hR, hPc', hG, nm, rs, hi, hr, hinl, hN⟩ :=
    sweepS_arm (R := RX (coX sccs0) T S x) (P := P') (E := viewX (coX sccs0) S x)
      (B := BX (coX sccs0) S x) hrun (fun c' _ => stripS_sure_in hb) (hVs b hb) h
  obtain ⟨hPX, hkeep⟩ := hP' c' hPc'
  have hr0 := h
  rw [sweepS_eq, hi] at hr0
  simp only [Option.bind_some] at hr0
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hr0
  have hwas : Drv.get (over e.2 V).sure b = Drv.get e.2 b := by
    show Drv.get (e.2 ++ V.sure) b = _
    rw [Total.get_append, hVs b hb]
    cases Drv.get e.2 b <;> rfl
  have ho' : memberSweep (Drv.senvOf T (S x).1 e.1 top (over e.2 V)) b nm must keep (Drv.get e.2 b)
      (Drv.get e.1 b) ((Drv.get top b).getD NeedOrd.none) = some o := by
    rw [← hwas]
    exact ho
  have hNK := hN o ho'
  have hv : viewX (coX sccs0) S x (⟨sureSet c'.1 b o.sur, c'.2⟩ : KX sccs0) = viewX (coX sccs0) S x c' :=
    stripS_sureSet c'.1 hb o.sur
  have hB : BX (coX sccs0) S x asks (⟨sureSet c'.1 b o.sur, c'.2⟩ : KX sccs0) = BX (coX sccs0) S x asks c' := by
    unfold BX
    rw [hv]
  refine ⟨⟨sureSet c'.1 b o.sur, c'.2⟩, asks, ?_, ⟨?_, hPX.2⟩, ?_, c', rfl, hNK,
    ⟨fun a => ?_, fun a s hs => ?_, fun a ha => ?_⟩, ⟨fun a ha => ?_, fun a ha => ?_⟩, hinl⟩
  · show RDem T S (S x).1 (viewX (coX sccs0) S x c1) asks (viewX (coX sccs0) S x ⟨sureSet c'.1 b o.sur, c'.2⟩) ∧ _
    rw [hv]
    exact hR
  · show PB T S c0 U x (viewX (coX sccs0) S x ⟨sureSet c'.1 b o.sur, c'.2⟩)
    rw [hv]
    exact hPX.1
  · rw [hv, hB]
    exact hG
  · show Treap.get (Treap.put mN b (holdS o.need)) a = (Drv.get (Drv.put e.1 b o.need) a).map holdS
    rw [Treap.get_put, drv_get_put]
    by_cases e' : a = b
    · rw [if_pos e', if_pos e'.symm]
      rfl
    · rw [if_neg e', if_neg (Ne.symm e')]
      exact hm1 a
  · have hs' : (Option.none : Option (Straight TM)) = some s := hs
    cases hs'
  · have ha' : (Drv.get (Drv.put e.1 b o.need) a).isSome = true := ha
    rw [drv_get_put] at ha'
    by_cases e' : b = a
    · exact e' ▸ hb
    · rw [if_neg e'] at ha'
      exact hm3 a ha'
  · show Drv.get (Treap.tap (Treap.put c'.1.rest.sure b o.sur)) a = Drv.get (Drv.put e.2 b o.sur) a
    rw [get_tap, Treap.get_put, drv_get_put]
    by_cases e' : a = b
    · rw [if_pos e', if_pos e'.symm]
    · rw [if_neg e', if_neg (Ne.symm e'), ← hs1 a ha, ← hkeep a ha]
      exact (get_tap c'.1.rest.sure a).symm
  · show Drv.get (Drv.put e.2 b o.sur) a = Option.none
    rw [drv_get_put, if_neg (fun e' : b = a => ha (e' ▸ hb))]
    exact hs2 a ha

/-- **The member step of the `%may` roll, with `IMX`.** -/
theorem imx_step {N : ClassN} {W : Option Noun} {c : KX sccs0} {V : Drv.Cache}
    (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) {p q : List Bell} {b : Bell}
    (hsplit : (S x).2 = p ++ b :: q) (hb : b ∈ (S x).1) {y y' : ESw} {c1 : KX sccs0}
    (h : mayOneE T (S x).1 V y b = some y') (hI : IMX T S n sccs0 N W x c p y c1)
    (P' : KX sccs0 → Prop)
    (hP' : ∀ c', P' c' → PX (coX sccs0) T S c0 U x c' ∧
      ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)
    (hrun : ∀ mN : FinMap Bell (Straight TM), MlNX (S x).1 y.1 [] mN → ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T (S x).1 y.1 [] (over y.2 V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow (RX (coX sccs0) T S x) P' (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C => runShape (S := LS) (Drv.senvOf T (S x).1 y.1 [] (over y.2 C)) Option.none nm GoalS.done)
        rsSt0 c1 rs
        (fun c' => InlI T S n (p ++ [b]) c.1 c'.1 ∧
          ∀ o, memberSweep (Drv.senvOf T (S x).1 y.1 [] (over y.2 V)) b nm false false (Drv.get y.2 b)
              (Drv.get y.1 b) NeedOrd.none = some o →
            N.may (C (mapN mN) (Frame.cacheNoun c1.1)) b.toNoun =
              some (C (mapN (Treap.put mN b (holdS o.need))) (Frame.cacheNoun (sureSet c'.1 b o.sur))))) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C y => mayOneE T (S x).1 C y b) y c1 y' (IMX T S n sccs0 N W x c (p ++ [b]) y') := by
  obtain ⟨mN, hMl, ⟨hS, hinl⟩, a0, hpre, hW⟩ := hI
  have h' : (sweepS T (S x).1 false false [] b V y).map (fun r => r.2) = some y' := h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
  have core := sweep_step (n := n) (c0 := c0) (U := U) (c := c) (ent := p ++ [b]) hVs hb hr hMl hS P' hP'
    (fun o c' => N.may (C (mapN mN) (Frame.cacheNoun c1.1)) b.toNoun =
      some (C (mapN (Treap.put mN b (holdS o.need))) (Frame.cacheNoun (sureSet c'.1 b o.sur)))) (hrun mN hMl)
  refine (core.map (fun r => r.2)).run ?_
  rintro c'' - ⟨c', rfl, hNK, hMl', hS', hinl'⟩
  exact ⟨_, hMl', ⟨hS', hinl'⟩, a0, by rw [rollB_snoc _ p b a0 _ hpre]; exact hNK, hW⟩

end Step

end Formalization.Link

#print axioms Formalization.Link.InlI.ent_congr
#print axioms Formalization.Link.sweep_step
#print axioms Formalization.Link.imx_step
