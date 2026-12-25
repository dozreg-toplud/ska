import proofs.Link.Analysis.Cole

/-!
# The helpers of the induction of `folT`, made once

As `proofs/Link/Support/Once.lean` (read its head): `folT` is the model of the inner trap of `+cole-match`
(`proofs/Link/Analysis/Cole.lean`), proved by `fun_induction` in the table `ColeUpdate`; its `match` has
overlapping patterns, so the induction makes `folT.match_3.congr_eq_1._sparseCasesOn_3`, here and not in a table.

A NEW MODEL OF THIS KIND GETS A FILE OF ITS OWN (named like this one, `Once` and the model), not a line in `Once.lean`: a change of
`Once.lean` rebuilds every table that imports it (`Inter` alone is four minutes).
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel SkaModel.Ana Compiler Hoon SkaModel.Total

/-- The induction of `folT` (table `ColeUpdate`). -/
theorem folT_once (fol : Noun) (tf : Sock) (axis : Nat) : folT fol tf axis = folT fol tf axis := by
  fun_induction folT fol tf axis <;> rfl

end Once
end Link
end Formalization
