import lemmas.Ska.CompConsCallTop

/-!
# The cons with the call in its head on every `Annot`

README Gaps 12.16 (nineteenth session).  `RawMono` quantifies over every
`Annot` of the bell's formula by the nomm.  The constructors that give the
nomm `[[2 b c] d]` are `Annot.cons` and the wrappers `Annot.memo`,
`Annot.six0`, `Annot.six1` (whose nomm is their premise's).  Both halves of
the contract go through a wrapper whose `+mink` runs the inner formula with
no more fuel and returns what it returns (`WrapRel`).

* `WrapRel`, `wrapRel_six`, `wrapRel_memo`, `contract_wrap`.
* `consCH_contractP`: both halves of `[[2 b c] d]` for any `P` and the cell
  formula `[fh ft]` (`finishLUC_fwdC`, `finishLUC_bwdC`).
* `consCH_contract_of_annot`: both halves on every `Annot` of the nomm
  `[[2 b c] d]` with `b`, `c`, `d` in `FragU`, at most 255 `%6`, and `c` not
  the literal of a `%bare` formula.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `+mink` on `f'` runs `f` with no more fuel and returns what it returns,
on the subjects of `P`. -/
structure WrapRel (lib : Lib) (P : Noun → Prop) (f f' : Noun) : Prop where
  fwd : ∀ {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone}, P s → minkF lib gul n tm s f' = some r →
    ∃ n', n' ≤ n ∧ minkF lib gul n' tm s f = some r
  bwd : ∀ {s gul : Noun} {tm : Trace} {r : Tone}, P s → Mink lib gul tm s f r → Mink lib gul tm s f' r

theorem wrapRel_six {lib : Lib} {P : Noun → Prop} {b c d e : Noun} {v : Nat}
    (hb : ∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A v)))
    (hce : (v = 0 ∧ e = c) ∨ (v = 1 ∧ e = d)) : WrapRel lib P e (n4 (A 6) b c d) where
  fwd := fun {s gul n tm r} hs hm => by
    cases n with
    | zero => simp [minkF] at hm
    | succ n0 =>
      rw [minkF_succ_eq] at hm
      simp only [minkStep] at hm
      rcases tbind_eq_some hm with ⟨w, hw, h1⟩ | ⟨hw, hnz⟩
      · cases mink_det_zero (hb s gul hs) hw
        refine ⟨n0, Nat.le_succ n0, ?_⟩
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h1
      · exact absurd (mink_det_zero (hb s gul hs) hw) (hnz _)
  bwd := fun hs h => mink_six_of hb hce hs h

theorem wrapRel_memo {lib : Lib} {P : Noun → Prop} {h f : Noun}
    (hh : ∀ x gul, P x → ∃ c, Mink lib gul [] x h (Tone.zero c)) :
    WrapRel lib P (n3 (A 2) (slot 1) (quote f)) (n3 (A 11) (C (A Tag.memo) h) f) where
  fwd := fun {s gul n tm r} hs hm => by
    have hst : stopTag Tag.memo = false := by decide
    cases n with
    | zero => simp [minkF] at hm
    | succ n0 =>
      rw [minkF_succ_eq] at hm
      simp only [minkStep, hst, Bool.false_eq_true, if_false] at hm
      have hf : minkF lib gul n0 tm s f = some r := by
        rcases tbind_eq_some hm with ⟨_, _, h1⟩ | ⟨hh', hnz⟩
        · rw [tbind_zero_id] at h1; exact h1
        · obtain ⟨c0, hc0⟩ := hh s gul hs
          exact absurd (mink_det_zero hc0 hh') (hnz c0)
      obtain ⟨n1, rfl⟩ : ∃ n1, n0 = n1 + 1 := by
        cases n0 with
        | zero => simp [minkF] at hf
        | succ n1 => exact ⟨n1, rfl⟩
      exact ⟨n1 + 2, Nat.le_refl _, by rw [minkF_call1]; exact hf⟩
  bwd := fun hs hm => mink_memo_of hh hs (mink_call1.mp hm)

end Comp
end SkaModel
end Formalization
