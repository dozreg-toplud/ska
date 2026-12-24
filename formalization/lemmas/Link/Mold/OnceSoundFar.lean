import lemmas.Link.Mold.CodeTab

/-!
# The helpers of the induction of `soundFarH`, made once (helper k28)

As `lemmas/Link/Mold/Once.lean` (read its head): the tables `Sound`, `RunShape` both prove the arm by the functional induction of
`soundFarH`, whose `match` has overlapping patterns, so the induction makes `soundFarH.match_1.congr_eq_1._sparseCasesOn_11`,
here and not in a table.
-/

namespace Formalization
namespace Link
namespace Once

open Nock SkaModel SkaModel.Comp Compiler

/-- The induction of `soundFarH`. -/
theorem soundFarH_once (cod : Bell → Option Nomm) (dep : Nat) (nom : Nomm) (ned : NeedOrd) : soundFarH cod dep nom ned = soundFarH cod dep nom ned := by
  fun_induction soundFarH cod dep nom ned <;> rfl

end Once
end Link
end Formalization

#print axioms Formalization.Link.Once.soundFarH_once
