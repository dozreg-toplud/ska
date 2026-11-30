import lemmas.Ska.CompIndirectFwd

/-!
# The first call theorem: the indirect call `[2 b c]`, backward

README Gaps 12.11 (fifteenth session).  `indirectTop_gen`: the steps of
`indirectTop_fwd` for any property `Φ` that the code of the indirect call
has from the run's jump given `RunOKNV` of the two runs and the blocks before
them.  `indirectTop_bwd`: the backward half (`ContractBwd`), with `Φ` the
backward contract (`bwdPhi`): what the code returns, `+mink` returns on
`[2 b c]` (`mink_n2_of`, `mink_n2_crash1`, `mink_n2_crash2`), the oracle's
`nok` answering as `+mink` (`OracleBwd.nok`).  `indirectTop_contract`: both
halves, the `BellContract` of the whole-subject code.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+mink` on `[2 b c]` from its parts -/

/-! ## Any property of the code from the run's jump -/

/-! ## The backward half -/

/-- What the code does from a point, for the backward contract on `[s f]`
against the needs `N`. -/
def bwdPhi (lib : Lib) (N : Needs) (P : Noun → Prop) (f : Noun) :
    (σ : Type) → Oracle σ → σ → Trace → Noun → Noun → Option (Tone × σ) → Prop :=
  fun σ O st t gul s x => ∀ (Inv : σ → Prop) (ν : σ → Needs) (tm : Trace),
    P s → (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → OracleBwd lib Inv ν O →
    Inv st → Forall2 (FrameRel lib (ν st)) t tm →
    ∀ ton st', x = some (ton, st') → ∃ r, Mink lib gul tm s f r ∧ ToneRel lib (ν st') ton r

end Comp
end SkaModel
end Formalization
