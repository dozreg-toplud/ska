import proofs.Sound.Interpreter.MinkExec

/-!
# The crash form for a first fact: a `%2` of `minkR` is no product of `nock`

`proofs/Sound/Interpreter/MinkExec.lean` has `minkR_of_nock` (a product of `nock` is a `%0` of `minkR`, from any trace and with
any scry gate) and `nock_of_minkR` (with no scry gate the converse), both for `Tone.zero`.  A link of the pill
that states a FAILURE at the level of a first fact says `minkR lib gul t s f = some (Tone.two tr)`; to read it as "the Nock of the
pill does not return" one needs

    minkR lib (A 0) t s f = some (Tone.two tr) → nock s f = none

**It is true as stated, and more is**: for EVERY scry gate, and for every tone that is not a `%0` (`%1`, a block,
as well as `%2`).  The argument is `minkR_of_nock` read backwards: if `nock s f = some p`, then `minkR lib gul t s
f = some (Tone.zero p)` for this very `gul` and `t`, and `minkR` is a function.

The refutation attempt.  A formula that loops: `minkR` is `none` there (no fuel is enough), not `some (Tone.two _)`,
so it is no instance of the hypothesis.  A formula that blocks (`%12` with a scry gate that answers `~`): `minkR` is
`some (Tone.one _)`, and `nock` is `none` (it has no opcode `12`): covered by `nock_none_of_minkR`.  A formula on
which `nock` returns but `minkR` crashes: excluded by `minkR_of_nock`, which holds at every scry gate because a run of
`nock` that returns executes no `%12`.  The converse (a `none` of `nock` is a `%2` of `minkR`) is FALSE (a loop), and
is not claimed.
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

/-- **THE CRASH FORM FOR A FIRST FACT**: where `minkR` returns `[%2 trace]`, `nock` does not return (any scry gate). -/
theorem nock_none_of_minkR_two {lib : Lib} {gul : Noun} {t : Trace} {s f : Noun} {tr : Trace}
    (h : minkR lib gul t s f = some (Tone.two tr)) : nock s f = none :=
  nock_none_of_minkR h (fun _ e => Tone.noConfusion e)

end SkaModel
end Formalization
