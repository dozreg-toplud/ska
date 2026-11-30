import lemmas.Compiler.CompSccOfHeightS

/-!
# The "lower" of `MemCallOk` from a ranked condensation (README Gaps 19 (g))

`MemCallOk` (the static facts of one call of a member run) asks, of a call `b` outside the
member's SCC `S`, that `b` is in the domain `D` of the table and lower than the SCC in
progress.  Here both come from state facts:

* `HtRank SC0 CALLS ht`: **the height clause asked of tracks P/Q**, on the nouns of the state: a
  callee `k'` of `k` (`CalleeIn CALLS`) outside `k`'s SCC is lower;
* `InSccs SC0`: the domain, the bells with an entry in `sccs.cache`;
* **`memCall_side`**: a call of a member is inside `S` (`hasInF` `&`) or outside it, in `InSccs`,
  and lower than the member;
* **`memCallOk_of_rank`**: `MemCallOk` at `D := InSccs SC0` and `h := ht m` from `memCallOk_of`,
  `HtRank`, `CalleeIn CALLS m b` (the member's `calls` entry holds the call) and `InSccs SC0 b`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The height clause** (asked of tracks P/Q): a callee `k'` of `k` outside the SCC `S` of `k`
in `sccs.cache` is lower than `k`. -/
def HtRank (SC0 CALLS : Noun) (ht : Noun → Nat) : Prop :=
  ∀ k k' S, getF mugF k SC0 = some (C (A 0) S) → CalleeIn CALLS k k' → k' ∉ tapList S → ht k' < ht k

end Compiler
end Formalization
