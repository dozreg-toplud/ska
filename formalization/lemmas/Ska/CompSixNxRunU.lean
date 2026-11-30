import lemmas.Ska.CompWhole
import lemmas.Ska.CompRunLC

/-!
# `runLC` with every `%6` under `%next` unwrapped (generated)

Written by `tools/gen/sixnxu.py` from the text of `runLC`
(`CompRunLC.lean`); do not edit by hand.  README Gaps 12.36: the semantic
check of `RunOKLT` (`CompSixNxCheck.lean`) runs the whole-subject code made
when every parent reads the UNWRAPPED need of a `%6` under `%next`.

* `unside`, `unwrapL`: a fork side `[bunt ~ [o a]~]` at label `o` is `a`.
* `runLCU`, `finishLUCU`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A side of a fork, unwrapped when it is the wrapper of `+past-fork`. -/
def unside : Nat × Lazy S → Nat × Lazy S
  | (o, Lazy.mk s [] [(o', a)]) =>
    if decide (s.ned = Need.none) && HoonSet.isEmpty s.lok && decide (o' = o) then (o, a)
    else (o, Lazy.mk s [] [(o', a)])
  | e => e

/-- Every fork side unwrapped. -/
def unwrapL : Lazy S → Lazy S
  | Lazy.mk s f b => Lazy.mk s (f.map fun e => (unside e.1, unside e.2)) b

end Comp
end SkaModel
end Formalization
