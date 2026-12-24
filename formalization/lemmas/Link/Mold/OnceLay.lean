import lemmas.Run.Model.Ska.CompTop

/-!
# The helpers of the inductions of `layJoin`, `layHed`, `laxOrd`, made once (helper k28)

As `lemmas/Link/Mold/Once.lean` (read its head) and `OnceFolT.lean`: the tables `LazeLerf` and `WalkLerf` both prove
`+lay-join`, `+lay-edit` (which opens `layHed`) and `+lax-ord` by the functional induction of the model.  Their `match`es
have overlapping patterns, so the inductions make `layJoin.match_1.congr_eq_1._sparseCasesOn_2` (`_7`, `_9`, `_11`),
`layHed.match_1.congr_eq_1._sparseCasesOn_2` and `laxOrd.match_1.congr_eq_1._sparseCasesOn_2`, here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel SkaModel.Comp

/-- The induction of `layJoin`. -/
theorem layJoin_once (a b : Lay) : layJoin a b = layJoin a b := by
  fun_induction layJoin a b <;> rfl

/-- The cases of `layHed`. -/
theorem layHed_once (a : Lay) : layHed a = layHed a := by
  fun_cases layHed a <;> rfl

/-- The induction of `laxOrd`. -/
theorem laxOrd_once (s : NeedOrd) (a b : Lay) : laxOrd s a b = laxOrd s a b := by
  fun_induction laxOrd s a b <;> rfl

end Once
end Link
end Formalization

#print axioms Formalization.Link.Once.layJoin_once
#print axioms Formalization.Link.Once.layHed_once
#print axioms Formalization.Link.Once.laxOrd_once
