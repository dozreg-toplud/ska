import proofs.Link.Support.SecondFactBase

/-!
# The match helper of `nommG`, made once

As `proofs/Link/Support/Once.lean` (read its head): the table `CoerceLazy` opens an equation of `nommG`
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
