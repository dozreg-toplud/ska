import lemmas.Ska.EvalFin

/-!
# The helpers of the induction of `haveAx`, made once (helper k28)

As `lemmas/Link/Mold/Once.lean` (read its head): the tables `Have`, `RunShape` both prove the arm by the functional induction of
`haveAx`, whose `match` has overlapping patterns, so the induction makes `haveAx.match_1.congr_eq_1._sparseCasesOn_3`, `_5`,
here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel SkaModel.PokeF

/-- The induction of `haveAx`. -/
theorem haveAx_once (s : Sock) (axe : Nat) : haveAx s axe = haveAx s axe := by
  fun_induction haveAx s axe <;> rfl

end Once
end Link
end Formalization

#print axioms Formalization.Link.Once.haveAx_once
