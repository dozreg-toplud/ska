import proofs.Link.Compile.MemStep
import proofs.Link.Compile.FixNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The member step of a sweep against the invariants

The counterpart of `ifx_step` (`MemStep.lean`) for `member` outside `%done`.

* **`sweep_step`**: the step of the restated function `sweepS` (any mode, `keep`, `top`), from the link of the shape
  walk in ONE form (`hrun`: an `ArmGrow` of `runShape` under the driver's shape environment, from the cache `c1`, with
  the Nock's side `NK o c'` said of the product `o` of the model's `memberSweep` and of the walk's cache `c'`).  Behind
  it the witness cache is `sureSet c' b o.sur`, whose view is the view of `c'`; the new map `put mN b [o.need 0 ~]`
  is `MlNX` of the restated function's new `map-local`, `sure.cache` is `SureNX` of the restated function's new
  running sure needs, and `InlI` is the walk's.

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
theorem InlI.ent_congr {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {X ent ent' : List Bell}
    {c c' : CacheX} (h : InlI T S n X ent c c') (he : ∀ a, a ∈ ent ↔ a ∈ ent') : InlI T S n X ent' c c' := by
  obtain ⟨hm, hg, hr, bs, hbs, f⟩ := h
  exact ⟨hm, hg, hr, bs, fun a => by rw [hbs a, he a], f⟩

section Step

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {n : Nat} {sccs0 : KC}
  {c0 U : Drv.Cache} {x : Bell}

/-- **The member step of a sweep on the restated function's state, with the Nock's tables.** -/
theorem sweep_step {c : KX sccs0} {must keep : Bool} {top : Drv.Tbl NeedOrd} {V : Drv.Cache}
    (hVs : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) (hVR : V.rets = sccs0.rets) {b : Bell} (hb : b ∈ (S x).1)
    {e : ESw} {r : SweepOut × ESw} {c1 : KX sccs0} {ent : List Bell}
    (h : sweepS T (S x).1 must keep top b V e = some r)
    {mN : FinMap Bell (Straight TM)} (hMl : MlNX (S x).1 e.1 [] mN)
    (hSide : SureNX (S x).1 e.2 (coX sccs0 c1))
    (P' : KX sccs0 → Prop)
    (hP' : ∀ c', P' c' → PX (coX sccs0) T S c0 U x c' ∧
      ∀ a ∈ (S x).1, Drv.get (coX sccs0 c').sure a = Drv.get (coX sccs0 c1).sure a)
    (NK : SweepOut → KX sccs0 → Prop)
    (hrun : ∀ nm, T.inl b = some nm → ∀ mi, Drv.mineOf V b = some mi → ∀ rs,
      runShape (S := LS) ((Drv.senvOf T (S x).1 e.1 top (over e.2 V)).withMine mi) nm GoalS.done rsSt0 = some rs →
      ArmGrow (RX (coX sccs0) T S x) P' (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
        (fun C => runShape (S := LS) ((Drv.senvOf T (S x).1 e.1 top (over e.2 C)).withMine mi) nm GoalS.done)
        rsSt0 c1 rs
        (fun c' => InlI T S n (S x).1 ent c.1 c'.1 ∧
          ∀ o, memberSweep ((Drv.senvOf T (S x).1 e.1 top (over e.2 V)).withMine mi) b nm (T.held b).1 (T.held b).2 must keep (Drv.get e.2 b)
              (Drv.get e.1 b) ((Drv.get top b).getD NeedOrd.none) = some o → NK o c')) :
    ArmGrowK (RX (coX sccs0) T S x) (PX (coX sccs0) T S c0 U x) (viewX (coX sccs0) S x) (BX (coX sccs0) S x)
      (fun C e => sweepS T (S x).1 must keep top b C e) e c1 r
      (fun c'' => ∃ c' : KX sccs0, c'' = ⟨sureSet c'.1 b r.1.sur, c'.2⟩ ∧ NK r.1 c' ∧
        MlNX (S x).1 r.2.1 [] (Treap.put mN b (holdS r.1.need)) ∧
        SureNX (S x).1 r.2.2 (coX sccs0 c'') ∧ InlI T S n (S x).1 ent c.1 c''.1) := by
  obtain ⟨hm1, hm2, hm3⟩ := hMl
  obtain ⟨hs1, hs2⟩ := hSide
  obtain ⟨c', asks, hR, hPc', hG, nm, mi, rs, hi, hmi, hr, hinl, hN⟩ :=
    sweepS_arm (R := RX (coX sccs0) T S x) (P := P') (E := viewX (coX sccs0) S x)
      (B := BX (coX sccs0) S x) hrun (fun c' _ => stripS_sure_in hb) (hVs b hb)
      (fun c' _ => (viewX_rets c').trans hVR.symm) (fun a c' e2 _ he => (BX_rets he).trans hVR.symm) h
  obtain ⟨hPX, hkeep⟩ := hP' c' hPc'
  have hr0 := h
  rw [sweepS_eq, hi] at hr0
  simp only [Option.bind_some] at hr0
  rw [show Drv.mineOf V b = some mi from hmi] at hr0
  simp only [Option.bind_some] at hr0
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hr0
  have hwas : Drv.get (over e.2 V).sure b = Drv.get e.2 b := by
    show Drv.get (e.2 ++ V.sure) b = _
    rw [Total.get_append, hVs b hb]
    cases Drv.get e.2 b <;> rfl
  have ho' : memberSweep ((Drv.senvOf T (S x).1 e.1 top (over e.2 V)).withMine mi) b nm (T.held b).1 (T.held b).2 must keep (Drv.get e.2 b)
      (Drv.get e.1 b) ((Drv.get top b).getD NeedOrd.none) = some o := by
    rw [← hwas]
    exact ho
  have hNK := hN o ho'
  have hv : viewX (coX sccs0) S x (⟨sureSet c'.1 b o.sur, c'.2⟩ : KX sccs0) = viewX (coX sccs0) S x c' :=
    stripS_sureSet sccs0.rets c'.1 hb o.sur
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
    · rw [ite_eq_left e', ite_eq_left e'.symm]
      rfl
    · rw [ite_eq_right e', ite_eq_right (Ne.symm e')]
      exact hm1 a
  · have hs' : (Option.none : Option (Straight TM)) = some s := hs
    cases hs'
  · have ha' : (Drv.get (Drv.put e.1 b o.need) a).isSome = true := ha
    rw [drv_get_put] at ha'
    by_cases e' : b = a
    · exact e' ▸ hb
    · rw [ite_eq_right e'] at ha'
      exact hm3 a ha'
  · show Drv.get (Treap.tap (Treap.put c'.1.rest.sure b o.sur)) a = Drv.get (Drv.put e.2 b o.sur) a
    rw [get_tap, Treap.get_put, drv_get_put]
    by_cases e' : a = b
    · rw [ite_eq_left e', ite_eq_left e'.symm]
    · rw [ite_eq_right e', ite_eq_right (Ne.symm e'), ← hs1 a ha, ← hkeep a ha]
      exact (get_tap c'.1.rest.sure a).symm
  · show Drv.get (Drv.put e.2 b o.sur) a = Option.none
    rw [drv_get_put, ite_eq_right (fun e' : b = a => ha (e' ▸ hb))]
    exact hs2 a ha

end Step

end Formalization.Link
