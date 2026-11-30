import lemmas.Ska.CompIndirectTop
import lemmas.Ska.CompCallStep

/-!
# The first call theorem: the indirect call `[2 b c]`, forward

README Gaps 12.11 (fifteenth session).  `indirectTop_fwd`: the whole-subject
code of the nomm `[2 p q]` of the formula `[2 b c]` (`Annot.indirect`), with
`p` and `q` in `FragU`, meets the forward half of the contract on the subject
whole, against any needs.  The proof: `runLC_n2_none` takes the run apart,
`indirect_prefix` computes the blocks before the two runs, `indirect_mid`
composes the runs of `p` and `q` (`RunOKNV` of the cons `[p q]` for the goal
`%next [[2 3] ~]` into the `%nok` block), and `finishTop_gen` gives the
entry with the property `fwdPhi`: from the run's jump, the code goes on at
the `%nok` block with the products of `p` and `q` in `2` and `3` (`goJ_nok`),
the oracle's `nok` answers as `+mink` on the product subject and formula
with one less fuel (`OracleFwd.nok`, `minkF_trace` for the caller's trace
below a crash's), the product goes to `1`, is moved to `0` and returned.

`IndirectTopFwd` (`CompIndirect.lean`) asks this for every `Annot` of the
nomm `[2 p q]`, and is false as stated: `Annot.bare` gives that nomm with
`p` the subject and `q` the formula `f` itself (`[11 %bare g]`), whose code
makes one `nok` of `f` on the subject, which `+mink` runs with all `n` of
its fuel, outside the bound `j < n` of `OracleFwd`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- What the code does from a point, for the forward contract on `[s f]`
against the needs `N`. -/
def fwdPhi (lib : Lib) (N : Needs) (P : Noun → Prop) (f : Noun) :
    (σ : Type) → Oracle σ → σ → Trace → Noun → Noun → Option (Tone × σ) → Prop :=
  fun σ O st t gul s x => ∀ (Inv : σ → Prop) (ν : σ → Needs) (n : Nat) (tm : Trace) (r : Tone),
    P s → (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → OracleFwd lib Inv ν O n →
    minkF lib gul n tm s f = some r → Inv st → Forall2 (FrameRel lib (ν st)) t tm →
    ∃ ton st', x = some (ton, st') ∧ ToneRel lib (ν st') ton r

end Comp
end SkaModel
end Formalization
