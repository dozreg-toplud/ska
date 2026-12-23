import lemmas.Ska.FolLoopFacts

/-!
# Safe nomms: the dropped computation returns, and at the same fuels on every subject

The compiler drops a computation only behind `+safe-nomm` (the folds of `+know`, a `%memo` clue, a dynamic
hint's formula) or `+safe-fol-fol` (the formula of the formula of an inlined call).  Neither admits a `%6`, a
call or a scry, and `+safe-nomm` admits no read.  So the path of `+mink` through the dropped formula is the
same on every subject:

* `annot_safe_total` (moved here from `KnowSound.lean`, the same text): a `+safe-nomm` nomm's formula returns;
* `annot_safe_fuel`: it returns at the same fuels on every subject, (FUEL-SAME);
* `annot_sff_fuel`: a `+safe-fol-fol` nomm's formula that returns a product on every subject returns at the
  same fuels on every subject.  The premise is needed: a read may crash on one subject and not on another, and
  what stands behind it in a cons is then run on one of them only.  At an inlined call the formula of the
  formula returns the callee's formula on every subject (the `Mink` premise of `Annot.inline`).

Both bottom out at the premise (FUEL-SAME) of a dropping constructor of `Annot` inside (`fold`, `six0`, `six1`,
`memo`): a safe nomm may itself come from a fold.

Track FIN, run twenty (the wide commit of the ruling (FUEL-SAME), 2026-12-23).
-/

namespace Formalization
namespace SkaModel

open Nock

namespace Bake

section MinkParts

variable {lib : Lib} {gul : Noun}

theorem mink_mk_six0 {x b c d p : Noun} (h1 : Mink lib gul [] x b (Tone.zero (A 0)))
    (h2 : Mink lib gul [] x c (Tone.zero p)) : Mink lib gul [] x (n4 (A 6) b c d) (Tone.zero p) := by
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  refine ⟨max n1 n2 + 1, ?_⟩
  rw [minkF_succ_eq]
  simp only [minkStep]
  rw [minkF_lift (Nat.le_max_left _ _) e1, tbind_zero]
  exact minkF_lift (Nat.le_max_right _ _) e2

theorem mink_mk_six1 {x b c d p : Noun} (h1 : Mink lib gul [] x b (Tone.zero (A 1)))
    (h2 : Mink lib gul [] x d (Tone.zero p)) : Mink lib gul [] x (n4 (A 6) b c d) (Tone.zero p) := by
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  refine ⟨max n1 n2 + 1, ?_⟩
  rw [minkF_succ_eq]
  simp only [minkStep]
  rw [minkF_lift (Nat.le_max_left _ _) e1, tbind_zero]
  exact minkF_lift (Nat.le_max_right _ _) e2

end MinkParts

/-- **A safe nomm is total**: on every subject, its formula returns. -/
theorem annot_safe_total {lib : Lib} {code : Bell → Option Nomm} :
    ∀ {Q f n}, Annot lib code Q f n → safeNomm n = true →
      ∀ x gul, Q x → ∃ y, Mink lib gul [] x f (Tone.zero y) := by
  intro Q f n h
  induction h with
  | cons _ _ ih1 ih2 =>
    intro hs x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hs
    obtain ⟨y1, h1⟩ := ih1 hs.1 x gul hx
    obtain ⟨y2, h2⟩ := ih2 hs.2 x gul hx
    exact ⟨_, mink_mk_cons h1 h2⟩
  | n1 => intro _ x gul _; exact ⟨_, mink_mk_n1 x _⟩
  | fold hv => intro _ x gul hx; exact ⟨_, hv x gul hx⟩
  | six0 hb _ _hfs ih =>
    intro hs x gul hx
    obtain ⟨y, h⟩ := ih hs x gul hx
    exact ⟨y, mink_mk_six0 (hb x gul hx) h⟩
  | six1 hb _ _hfs ih =>
    intro hs x gul hx
    obtain ⟨y, h⟩ := ih hs x gul hx
    exact ⟨y, mink_mk_six1 (hb x gul hx) h⟩
  | n11s _ ih =>
    intro hs x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hs
    obtain ⟨y, h⟩ := ih hs.2 x gul hx
    exact ⟨y, mink_mk_n11s _ h⟩
  | n11d _ _ ih1 ih2 =>
    intro hs x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hs
    obtain ⟨c, h1⟩ := ih1 hs.1.2 x gul hx
    obtain ⟨y, h2⟩ := ih2 hs.2 x gul hx
    exact ⟨y, mink_mk_n11d _ h1 h2⟩
  | n11c _ _ ih1 ih2 =>
    intro hs x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hs
    obtain ⟨c, h1⟩ := ih1 hs.1.2 x gul hx
    obtain ⟨y, h2⟩ := ih2 hs.2 x gul hx
    exact ⟨y, mink_ctag_iff.mpr (mink_mk_n11d _ h1 h2)⟩
  | mean _ _ _ _ _ _hfc ih1 ih2 =>
    intro hs x gul hx
    simp only [safeNomm, Bool.and_eq_true] at hs
    obtain ⟨c, h1⟩ := ih1 hs.1 x gul hx
    obtain ⟨y, h2⟩ := ih2 hs.2 x gul hx
    exact ⟨y, mink_mk_n11d _ h1 h2⟩
  | memo hh _ _hfs ih =>
    intro hs x gul hx
    obtain ⟨y, h⟩ := ih hs x gul hx
    exact ⟨y, (mink_memo_iff (hh x gul hx)).mpr h⟩
  | _ => intro hs; simp [safeNomm] at hs

/-- **A safe nomm takes one path**: its formula returns at the same fuels on every subject. -/
theorem annot_safe_fuel {lib : Lib} {code : Bell → Option Nomm} :
    ∀ {Q f n}, Annot lib code Q f n → safeNomm n = true → FuelSame lib Q f := by
  intro Q f n h
  induction h with
  | cons h1 _ ih1 ih2 =>
    intro hs
    simp only [safeNomm, Bool.and_eq_true] at hs
    exact FuelSame.cons (annot_safe_total h1 hs.1) (ih1 hs.1) (ih2 hs.2)
  | n1 => intro _; exact FuelSame.quote _
  | fold _ hf => intro _; exact hf
  | six0 hb _ hf ih => intro hs; exact FuelSame.six0 _ hb hf (ih hs)
  | six1 hb _ hf ih => intro hs; exact FuelSame.six1 _ hb hf (ih hs)
  | n11s _ ih =>
    intro hs
    simp only [safeNomm, Bool.and_eq_true] at hs
    exact FuelSame.hintS _ (ih hs.2)
  | n11d h1 _ ih1 ih2 =>
    intro hs
    simp only [safeNomm, Bool.and_eq_true] at hs
    exact FuelSame.hintD _ (annot_safe_total h1 hs.1.2) (ih1 hs.1.2) (ih2 hs.2)
  | n11c h1 _ ih1 ih2 =>
    intro hs
    simp only [safeNomm, Bool.and_eq_true] at hs
    exact FuelSame.hintC _ _ (annot_safe_total h1 hs.1.2) (ih1 hs.1.2) (ih2 hs.2)
  | mean h1 _ _ _ _ _ ih1 ih2 =>
    intro hs
    simp only [safeNomm, Bool.and_eq_true] at hs
    exact FuelSame.mean (annot_safe_total h1 hs.1) (ih1 hs.1) (ih2 hs.2)
  | memo hh _ hf ih => intro hs; exact FuelSame.memo hh hf (ih hs)
  | _ => intro hs; simp [safeNomm] at hs

/-- **A `+safe-fol-fol` nomm takes one path where it returns**: if its formula returns a product on every
subject, it returns at the same fuels on every subject. -/
theorem annot_sff_fuel {lib : Lib} {code : Bell → Option Nomm} :
    ∀ {Q f n}, Annot lib code Q f n → safeFolFol n = true → RetsOn lib Q f → FuelSame lib Q f := by
  intro Q f n h
  induction h with
  | cons _ _ ih1 ih2 =>
    intro hs hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    exact FuelSame.cons hr.cons_left (ih1 hs.1 hr.cons_left) (ih2 hs.2 hr.cons_right)
  | n0 => intro _ _; exact FuelSame.slot _
  | n1 => intro _ _; exact FuelSame.quote _
  | fold _ hf => intro _ _; exact hf
  | six0 hb _ hf ih => intro hs hr; exact FuelSame.six0 _ hb hf (ih hs (hr.six0_branch hb))
  | six1 hb _ hf ih => intro hs hr; exact FuelSame.six1 _ hb hf (ih hs (hr.six1_branch hb))
  | n11s _ ih =>
    intro hs hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    exact FuelSame.hintS _ (ih hs.2 hr.hintS_body)
  | n11d h1 _ _ ih2 =>
    intro hs hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    exact FuelSame.hintD _ (annot_safe_total h1 hs.1.2) (annot_safe_fuel h1 hs.1.2) (ih2 hs.2 hr.hintD_body)
  | n11c h1 _ _ ih2 =>
    intro hs hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    exact FuelSame.hintC _ _ (annot_safe_total h1 hs.1.2) (annot_safe_fuel h1 hs.1.2) (ih2 hs.2 hr.hintC_body)
  | mean h1 _ _ _ _ _ _ ih2 =>
    intro hs hr
    simp only [safeFolFol, Bool.and_eq_true] at hs
    exact FuelSame.mean (annot_safe_total h1 hs.1) (annot_safe_fuel h1 hs.1) (ih2 hs.2 hr.hintD_body)
  | memo hh _ hf ih => intro hs hr; exact FuelSame.memo hh hf (ih hs hr.memo_call)
  | _ => intro hs; simp [safeFolFol] at hs

end Bake

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Bake.annot_safe_fuel
#print axioms Formalization.SkaModel.Bake.annot_sff_fuel
