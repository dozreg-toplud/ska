import proofs.Link.Hoon.TreapKey

/-!
# `+cole-put` and the coherence of `cole` (track P, README Gaps 23)

The maps of `cole.jets`: `call` (bell to ring) and `back` (ring to the set of
its bells), at the level of `FinMap` (`ColeM`), with `+cole-put`
(`colePutM`: `+put:by` on `call`, `+put:ju` on `back`) and the coherence
`ColeCohM` (`call` maps `b` to `r` iff `b` is in `back` of `r`).

* `coleCohM_put`: `+cole-put` of a bell that has no ring keeps coherence.
-/

namespace Formalization
namespace Compiler

variable {κ ρ : Type} [DecidableEq κ] [DecidableEq ρ]

/-- `cole` at the map level. -/
structure ColeM (κ ρ : Type) where
  call : FinMap κ ρ
  back : FinMap ρ (FinMap κ Unit)

/-- `call` maps `b` to `r` iff `b` is in `back` of `r`. -/
def ColeCohM (c : ColeM κ ρ) : Prop :=
  ∀ b r, c.call.get b = some r ↔ ∃ S, c.back.get r = some S ∧ S.get b = some ()

/-- `+cole-put`: `[(~(put by call.c) b r) (~(put ju back.c) r b)]`. -/
def colePutM (b : κ) (r : ρ) (c : ColeM κ ρ) : ColeM κ ρ :=
  ⟨c.call.put b r, c.back.put r (((c.back.get r).getD FinMap.empty).put b ())⟩

theorem coleCohM_put {c : ColeM κ ρ} {b : κ} (r : ρ) (h : ColeCohM c) (hb : c.call.get b = none) :
    ColeCohM (colePutM b r c) := by
  intro b' r'
  simp only [colePutM, FinMap.get, FinMap.put]
  by_cases e : b' = b
  · subst e
    by_cases er : r' = r
    · subst er; simp only [if_true, true_iff]; exact ⟨_, rfl, by simp⟩
    · have h1 := h b' r'
      simp only [FinMap.get] at hb h1
      rw [hb] at h1
      simp only [er, if_false, if_true, Option.some.injEq]
      constructor
      · intro hh; exact absurd hh.symm er
      · intro hh; exact absurd (h1.2 hh) (by simp)
  · by_cases er : r' = r
    · subst er
      have h1 := h b' r'
      simp only [FinMap.get] at h1
      simp only [e, if_false, if_true]
      constructor
      · intro hc
        obtain ⟨S, hS, hSb⟩ := h1.1 hc
        refine ⟨_, rfl, ?_⟩
        simp [e, hS, hSb]
      · rintro ⟨S, hS, hSb⟩
        cases hS
        simp only [e, if_false] at hSb
        rcases hbk : c.back.1 r' with _ | S0
        · rw [hbk] at hSb; exact absurd hSb (by show (none : Option Unit) ≠ some (); simp)
        · rw [hbk] at hSb; exact h1.2 ⟨S0, hbk, hSb⟩
    · have h1 := h b' r'
      simp only [FinMap.get] at h1
      simp only [e, er, if_false]
      exact h1

end Compiler
end Formalization
