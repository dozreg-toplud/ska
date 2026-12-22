import lemmas.Ska.MinkTrace

/-!
# The frames that `+mink` pushes on a crash trace have stop tags (track BWD, run three, 2026-12-22)

`minkF_stop`: a crash of `+mink` from the trace `tm` is `pre ++ tm`, and every frame of `pre` has a stop tag
(`?(%hunk %hand %lose %mean %spot)`: the frame of a dynamic hint, or of a failed scry).  It is `minkF_trace` (the
run from `tm` is the run from `~` with `tm` under the frames of the crash) and `minkF_good` (the frames of a
crash are pushed ones or frames of the start) of `lemmas/Ska/MinkTrace.lean`, read together.  `mink_stop` is the
same for `Mink`.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **A crash trace of `+mink` from `tm` is `pre ++ tm`, every frame of `pre` with a stop tag.** -/
theorem minkF_stop (lib : Lib) (gul : Noun) (n : Nat) (tm : Trace) (s f : Noun) (t : Trace)
    (h : minkF lib gul n tm s f = some (Tone.two t)) :
    ∃ pre, t = pre ++ tm ∧ ∀ fr ∈ pre, stopTag fr.1 = true := by
  rw [minkF_trace] at h
  obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.1 h
  cases r0 with
  | zero p => cases hr
  | one p => cases hr
  | two pre =>
    have e : pre ++ tm = t := by
      simpa [Tone.app] using hr
    refine ⟨pre, e.symm, fun fr hfr => ?_⟩
    rcases minkF_good lib gul n [] s f _ h0 pre rfl fr hfr with hs | hin
    · exact hs
    · cases hin

/-- The same for `Mink`. -/
theorem mink_stop (lib : Lib) (gul : Noun) (tm : Trace) (s f : Noun) (t : Trace)
    (h : Mink lib gul tm s f (Tone.two t)) :
    ∃ pre, t = pre ++ tm ∧ ∀ fr ∈ pre, stopTag fr.1 = true := by
  obtain ⟨n, hn⟩ := h
  exact minkF_stop lib gul n tm s f t hn

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.minkF_stop
#print axioms Formalization.SkaModel.mink_stop
