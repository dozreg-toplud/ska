import lemmas.Link.Mold.Ovum
import lemmas.Link.State.FastMold

/-!
# `validOvum?` in the poke (helper k22, 2026-12-24)

`Top.pokeArm`, the model function of `s2/poke`, reads its sample by `Top.ovumOf?`, which leaves the list of a `%fast`
unchecked; `+validate-ovum` checks it (`validOvum?`).  Where the whole arm of the model returns, the list was well
shaped (`Compiler.FastM.fastRoll_shape`), so `validOvum?` returns the same ovum: the caller `+poke` gets the
hypothesis of the link of `+validate-ovum` from its own.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel Compiler Compiler.FastM Formalization.SkaModel.Top Formalization.SkaModel.Total
open Formalization.SkaModel.Frame

/-- The two differ at an ill shaped `%fast` only. -/
theorem validOvum_of {n : Noun} {ov : Ovum} (h : ovumOf? n = some ov)
    (hs : ∀ r p, ov = Ovum.fast r p → fastShape p = true) : validOvum? n = some ov := by
  rcases n with a | ⟨t | ⟨t1, t2⟩, a | ⟨x, y⟩⟩
  · simp [ovumOf?] at h
  · simp [ovumOf?] at h
  · simp only [ovumOf?] at h
    simp only [validOvum?]
    split at h
    · rw [if_pos (by assumption)]; exact h
    · rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨b, hb, m, hm, rfl⟩ := h
        rw [hb, Option.bind_some]
        rcases y with (_ | _ | _) | _ <;> simp [flagOf?] at hm <;> subst hm <;> rfl
      · rw [if_neg (by assumption)]
        split at h
        · rw [if_pos (by assumption)]
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨r, hr, rfl⟩ := h
          rw [if_pos (hs r y rfl)]
          rcases x with (_ | _ | _) | _ <;> simp [flagOf?] at hr <;> subst hr <;> rfl
        · cases h
  · simp [ovumOf?] at h
  · simp [ovumOf?] at h

/-- **From the poke**: where the model of `+poke` returns, `+validate-ovum` returns the ovum that it reads. -/
theorem validOvum_of_pokeArm {s : SX} {pend ovo : Noun} {r : _} (h : pokeArm s pend ovo = some r) :
    ∃ ov, validOvum? ovo = some ov ∧ ovumOf? ovo = some ov := by
  unfold pokeArm at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ov, ho, q, hq, -⟩ := h
  refine ⟨ov, validOvum_of ho fun r p e => ?_, ho⟩
  subst e
  cases hf : fastShape p with
  | true => rfl
  | false =>
    rw [pokeP_fast_ill s r hf] at hq
    cases hq

end Link
end Formalization

#print axioms Formalization.Link.validOvum_of
#print axioms Formalization.Link.validOvum_of_pokeArm
