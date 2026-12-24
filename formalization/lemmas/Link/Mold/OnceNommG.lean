import lemmas.Link.L2Base

/-!
# The match helper of `nommG`, made once (helper k28)

As `lemmas/Link/Mold/Once.lean` (read its head): the tables `CoerceLazy` and `Cull` both open an equation of `nommG`
at a node its patterns do not decide, and Lean then makes `nommG.match_1.congr_eq_1._sparseCasesOn_3`, here and not in
a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel Compiler

/-- The first equation of the `match` on the test of a `%6` node: naming it makes its helper here. -/
theorem nommG_match_once : True := by
  have _h := @Formalization.Link.nommG.match_1.congr_eq_1.{1}
  trivial

end Once
end Link
end Formalization

#print axioms Formalization.Link.Once.nommG_match_once
