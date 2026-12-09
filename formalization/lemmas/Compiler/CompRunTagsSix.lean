import lemmas.Compiler.CompRunTags
import lemmas.Compiler.CompRunAllSix

/-!
# The counters, the mode and the tags on the class with `%6`

`up_runLC6`: every run of `SixOk` goes up the order (`UpM`, `Ska/GenUp.lean`: the counters grow,
the mode and the tags stay), as `up_runLC` on the plain class.  Both read off `up_runLCAll`
(`CompRunTags.lean`, track M56), the one walk `walk_runLCX` at `UpM`, whose obligation at `%6` is the four
phases under `%next` (`up_sixNextLC`, also there).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **Every run of the class with `%6` keeps the counters growing, the mode
and the tags**: `up_runLCAll` (`CompRunTags.lean`), the walk `walk_runLCX` at `UpM`. -/
theorem up_runLC6 (env : CallEnv) : ∀ (n : Nomm), SixOk n = true → ∀ (msup : Option Nomm) (goal : CGoalL CSet)
    (region : List Nat), UpM (runLC env msup n goal region : CM (TreapMap mugF) (NextL CSet)) :=
  fun n _ => up_runLCAll env n

end Compiler
end Formalization
