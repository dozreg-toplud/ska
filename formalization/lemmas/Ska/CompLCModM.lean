import lemmas.Ska.CompLCMod
import lemmas.Ska.CompRunLCM

/-!
# `runLCM env mono` as a model of the run (generated)

Written by `tools/gen/lokr.py`; do not edit by hand.  `lcModM env mono`:
`runLCM env mono` meets the equations of `LCMod` (CompLCMod.lean), each by
`rfl` but `%2` without a bell (`callLM_none`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`runLCM env mono` is a model of the run** (`%2` without a bell: `callLM_none`). -/
def lcModM (env : CallEnv) (mono : Bool) : LCMod S Map where
  env := env
  run := runLCM env mono
  cons _ _ _ _ _ := rfl
  n0 _ _ _ _ := rfl
  n1 _ _ _ _ := rfl
  n2 sup p q goal region := callLM_none env mono _ _ p q sup goal region
  n3 _ _ _ _ := rfl
  n4 _ _ _ _ := rfl
  n5 _ _ _ _ _ := rfl
  n7 _ _ _ _ _ := rfl
  n10 _ _ _ _ _ _ := rfl

end Comp
end SkaModel
end Formalization
