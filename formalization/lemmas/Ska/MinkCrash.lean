import lemmas.Ska.MinkExec

/-!
# The crash form for layer one: a `%2` of `minkR` is no product of `nock` (track CC, run one, 2026-12-23)

`lemmas/Ska/MinkExec.lean` has `minkR_of_nock` (a product of `nock` is a `%0` of `minkR`, from any trace and with
any scry gate) and `nock_of_minkR` (with no scry gate the converse), both for `Tone.zero`.  A link of the pill
that states a FAILURE on layer one says `minkR lib gul t s f = some (Tone.two tr)`; to read it as "the Nock of the
pill does not return" one needs

    minkR lib (A 0) t s f = some (Tone.two tr) → nock s f = none

**It is true as stated, and more is**: for EVERY scry gate, and for every tone that is not a `%0` (`%1`, a block,
as well as `%2`).  The argument is `minkR_of_nock` read backwards: if `nock s f = some p`, then `minkR lib gul t s
f = some (Tone.zero p)` for this very `gul` and `t`, and `minkR` is a function.

The refutation attempt (asked by the brief).  A formula that loops: `minkR` is `none` there (no fuel is enough),
not `some (Tone.two _)`, so it is no instance of the hypothesis.  A formula that blocks (`%12` with a scry gate
that answers `~`): `minkR` is `some (Tone.one _)`, and `nock` is `none` (it has no opcode `12`): covered by
`nock_none_of_minkR_one`.  A formula on which `nock` returns but `minkR` crashes: excluded by `minkR_of_nock`,
which holds at every scry gate because a run of `nock` that returns executes no `%12`.  The converse (a `none` of
`nock` is a `%2` of `minkR`) is FALSE (a loop), and is not claimed.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **A tone of `minkR` that is not a `%0` is no product of `nock`**, from any trace and with any scry gate. -/
theorem nock_none_of_minkR {lib : Lib} {gul : Noun} {t : Trace} {s f : Noun} {r : Tone}
    (h : minkR lib gul t s f = some r) (hr : ∀ p, r ≠ Tone.zero p) : nock s f = none := by
  cases e : nock s f with
  | none => rfl
  | some p =>
    rw [minkR_of_nock lib gul t e] at h
    exact absurd (Option.some.inj h).symm (hr p)

/-- **THE CRASH FORM FOR LAYER ONE**: where `minkR` returns `[%2 trace]`, `nock` does not return (any scry gate). -/
theorem nock_none_of_minkR_two {lib : Lib} {gul : Noun} {t : Trace} {s f : Noun} {tr : Trace}
    (h : minkR lib gul t s f = some (Tone.two tr)) : nock s f = none :=
  nock_none_of_minkR h (fun _ e => Tone.noConfusion e)

/-- Where `minkR` blocks (`[%1 block]`), `nock` does not return. -/
theorem nock_none_of_minkR_one {lib : Lib} {gul : Noun} {t : Trace} {s f : Noun} {b : Noun}
    (h : minkR lib gul t s f = some (Tone.one b)) : nock s f = none :=
  nock_none_of_minkR h (fun _ e => Tone.noConfusion e)

/-- The statement of the brief, word for word (the scry gate `A 0`). -/
theorem nock_none_of_minkR_two_nil {lib : Lib} {t : Trace} {s f : Noun} {tr : Trace}
    (h : minkR lib (A 0) t s f = some (Tone.two tr)) : nock s f = none :=
  nock_none_of_minkR_two h

/-- With no scry gate: `nock` returns exactly where `minkR` returns a `%0`. -/
theorem nock_eq_none_iff_minkR {lib : Lib} {t : Trace} {s f : Noun} :
    nock s f = none ↔ ∀ p, minkR lib (A 0) t s f ≠ some (Tone.zero p) := by
  constructor
  · intro h p hp
    rw [nock_of_minkR hp] at h
    cases h
  · intro h
    cases e : nock s f with
    | none => rfl
    | some p => exact absurd (minkR_of_nock lib (A 0) t e) (h p)

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.nock_none_of_minkR
#print axioms Formalization.SkaModel.nock_none_of_minkR_two
#print axioms Formalization.SkaModel.nock_none_of_minkR_one
#print axioms Formalization.SkaModel.nock_none_of_minkR_two_nil
#print axioms Formalization.SkaModel.nock_eq_none_iff_minkR
