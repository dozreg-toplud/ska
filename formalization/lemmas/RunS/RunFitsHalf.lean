import lemmas.RunS.RunShapeMede
import lemmas.RunS.RunFitsLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-fits` through the halves of `+mede` (track RN1, run forty-three, 2026-12-23)

For (FITS) of a recorded request, beside `RunFitsLook.lean` (the looks): the records of the loop of `+mede` are
halves of the need that the gate made, at the places that the cut goes down to (`descend`).

* `softOk_at`: the gate `ok` at a register that the node has;
* `softOk_half`, `softFits_half`: a half;
* `halvesClosed_fits`: "the need fits at the place" is `HalvesClosed` (`RunMedeSoft.lean`). -/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The gate `ok` of `+soft-fits` at a register that the node has at the axis `z`, seen at the axis `z` of the
prefix. -/
theorem softOk_at {axs : List (Nat × Nat)} {node pre x r z : Nat}
    (hl : axs.lookup r = some (Hoon.pegF node z)) (hn : node ≠ 0) (hp : 1 ≤ pre) (hz : 1 ≤ z)
    (hx : x = Hoon.pegF pre z) : softOk axs node pre x r = some true := by
  simp [softOk, hl, hn, gep_under hp hz hx]

/-- **The gate `ok` at a half**: a register that is accepted at the axis `x` of the half `2 + i` of the noun is
accepted at the axis `x`, at the place that the cut goes down to. -/
theorem softOk_half {axs : List (Nat × Nat)} {nd pr x r i : Nat} (hi : i < 2) (hx : 1 ≤ x)
    (h : softOk axs nd pr (Hoon.pegF (2 + i) x) r = some true) :
    softOk axs (descend (nd, pr) i).1 (descend (nd, pr) i).2 x r = some true := by
  cases hl : axs.lookup r with
  | none => simp [softOk, hl]
  | some a =>
    by_cases hn : nd = 0
    · simp [softOk, hl, hn] at h
    · simp only [softOk, hl, if_neg hn] at h
      cases hg : gep pr (Hoon.pegF (2 + i) x) with
      | none => rw [hg] at h; simp at h
      | some y0 =>
        cases y0 with
        | none => rw [hg] at h; simp at h
        | some y =>
          rw [hg] at h
          have ha : a = Hoon.pegF nd y := by simpa using h
          obtain ⟨hp1, hy1, hb, _⟩ := gep_some' hg
          have hn1 : 1 ≤ nd := by omega
          by_cases h1 : pr = 1
          · subst h1
            rw [descend_one hn hi]
            rw [zpeg_left y hy1] at hb
            refine softOk_at (z := x) (hl.trans ?_) (by have := mpeg_pos hn1 (b := 2 + i) (by omega); omega)
              (Nat.le_refl 1) hx (zpeg_left x hx).symm
            rw [ha, ← hb, mpeg_assoc nd (by omega) x hx]
          · have h2 : 2 ≤ pr := by omega
            have hm : 1 ≤ mas pr := by have := mas_lt pr h2; have := mas_pos pr h2; omega
            have c1 := capmas_zpeg (2 + i) (by omega) x hx
            have c2 := capmas_zpeg pr h2 y hy1
            rw [hb] at c1
            have hcap : cap pr = cap (2 + i) := c2.1.symm.trans c1.1
            have hmas : Hoon.pegF (mas pr) y = Hoon.pegF (mas (2 + i)) x := c2.2.symm.trans c1.2
            have hp0 : pr ≠ 0 := by omega
            have hd : descend (nd, pr) i = (nd, mas pr) ∧ mas (2 + i) = 1 := by
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
              · have hc2 : cap pr = 2 := by rw [hcap]; simp [cap]
                refine ⟨?_, by simp [mas]⟩
                unfold descend softHalves
                simp only [if_neg hn, if_neg h1, if_neg hp0, if_pos hc2]
                simp
              · have hc3 : cap pr ≠ 2 := by rw [hcap]; simp [cap]
                refine ⟨?_, by simp [mas]⟩
                unfold descend softHalves
                simp only [if_neg hn, if_neg h1, if_neg hp0, if_neg hc3]
                simp
            rw [hd.1]
            rw [hd.2, zpeg_left x hx] at hmas
            exact softOk_at (z := y) (hl.trans (by rw [ha])) hn hm hy1 hmas.symm

/-- **A half**: a need that fits at the axis `x` of the half `2 + i` of the noun fits at the axis `x`, at the
place that the cut goes down to. -/
theorem softFits_half (axs : List (Nat × Nat)) {nd pr i : Nat} (hi : i < 2) (n : Need) (x : Nat) (hx : 1 ≤ x)
    (h : softFits axs nd pr n (Hoon.pegF (2 + i) x) = some true) :
    softFits axs (descend (nd, pr) i).1 (descend (nd, pr) i).2 n x = some true :=
  softFits_trans axs (fun y x' => 1 ≤ x' ∧ y = Hoon.pegF (2 + i) x')
    (fun y x' ht => ⟨⟨mpeg_pos ht.1 (by omega), by rw [ht.2]; exact mpeg_assoc (2 + i) ht.1 2 (by omega)⟩,
      ⟨mpeg_pos ht.1 (by omega), by rw [ht.2]; exact mpeg_assoc (2 + i) ht.1 3 (by omega)⟩⟩)
    (fun y x' r ht h => by rw [ht.2] at h; exact softOk_half hi ht.1 h) n _ x ⟨hx, rfl⟩ h

/-- **"The need fits at the place" is kept by the halves** (`HalvesClosed` of `RunMedeSoft.lean`): what the
records of the loop of `+mede` are stated with. -/
theorem halvesClosed_fits (axs : List (Nat × Nat)) :
    HalvesClosed (fun nd e pr => softFits axs nd pr e 1 = some true) := by
  intro nd pr h t e he hs
  have hh : softFits axs nd pr h (Hoon.pegF 1 2) = some true ∧
      softFits axs nd pr t (Hoon.pegF 1 3) = some true := by
    rcases he with rfl | ⟨r, rfl⟩
    · rw [softFits] at hs; exact andB_true hs
    · rw [softFits] at hs; exact andB_true (andB_true hs).2
  have e2 : Hoon.pegF 1 2 = Hoon.pegF (2 + 0) 1 := by rw [zpeg_left 2 (by omega), zpeg_one]
  have e3 : Hoon.pegF 1 3 = Hoon.pegF (2 + 1) 1 := by rw [zpeg_left 3 (by omega), zpeg_one]
  rw [e2, e3] at hh
  exact ⟨softFits_half axs (by omega) h 1 (Nat.le_refl 1) hh.1,
    softFits_half axs (by omega) t 1 (Nat.le_refl 1) hh.2⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.softOk_half
#print axioms Formalization.SkaModel.RunSpec.halvesClosed_fits
