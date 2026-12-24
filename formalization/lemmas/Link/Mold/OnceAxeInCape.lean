import lemmas.Run.Model.Ska.AxeIn

/-!
# The helpers of the induction of `axeInCape`, made once (helper k21)

As `lemmas/Link/Mold/Once.lean` (read its head) and `OnceFolT.lean`: the tables `Inter` and `CoerceLazy` prove the trap
of `+axe-in-less-cape` by `fun_induction`, and its `match` has overlapping patterns, so the induction makes
`axeInCape.match_1.congr_eq_1._sparseCasesOn_2`, here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel SkaModel.Comp

/-- The induction of `axeInCape`. -/
theorem axeInCape_once (axe : Nat) (less : Cape) : axeInCape axe less = axeInCape axe less := by
  fun_induction axeInCape axe less <;> rfl

end Once
end Link
end Formalization

#print axioms Formalization.Link.Once.axeInCape_once
