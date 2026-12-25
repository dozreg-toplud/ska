import proofs.Model.Ska.CoerceLazy

/-!
# The helpers of the induction of `usesUp`, made once

As `proofs/Link/Support/Once.lean` (read its head) and `OnceFolT.lean`: the table `CoerceLazy` (and the instance `keepsDropS_sureLoopS` of `CoerceSure.lean`)
proves the arm of this model by `fun_induction`, and its `match` has overlapping patterns, so the induction makes
`usesUp.match_1.congr_eq_1._sparseCasesOn_4` here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock Compiler SkaModel SkaModel.Comp

/-- The induction of `usesUp`. -/
theorem usesUp_once (ned tgt : Need) : usesUp ned tgt = usesUp ned tgt := by
  fun_induction usesUp ned tgt <;> rfl

end Once
end Link
end Formalization
