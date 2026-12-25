import proofs.Model.Ska.CoerceSoft

/-!
# The helpers of the induction of `needHasNone`, made once

As `proofs/Link/Support/Once.lean` (read its head) and `OnceFolT.lean`: the tables `CoerceSoft` and `SoftEmit`
prove the arm of this model by `fun_induction`, and its `match` has overlapping patterns, so the induction makes
`needHasNone.match_1.congr_eq_1._sparseCasesOn_3` here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock Compiler SkaModel SkaModel.Comp

/-- The induction of `needHasNone`. -/
theorem needHasNone_once (ned : Need) : needHasNone ned = needHasNone ned := by
  fun_induction needHasNone ned <;> rfl

end Once
end Link
end Formalization
