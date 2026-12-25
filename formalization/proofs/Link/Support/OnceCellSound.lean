import proofs.Model.Ska.SofModel

/-!
# The helpers of the induction of `cellSound`, made once

As `proofs/Link/Support/Once.lean` (read its head): the tables `RunShape` and `RunTrap` both prove `+cell-sound` by the
functional induction of `cellSound`, whose `match` has overlapping patterns, so the induction makes
`cellSound.match_1.congr_eq_1._sparseCasesOn_5`, here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel SkaModel.Comp Compiler

/-- The induction of `cellSound`. -/
theorem cellSound_once (k : Sock) (ned : NeedOrd) : cellSound k ned = cellSound k ned := by
  fun_induction cellSound k ned <;> rfl

end Once
end Link
end Formalization
