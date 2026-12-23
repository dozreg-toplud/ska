import lemmas.Run.Model.Ska.Types

/-!
# `+sound-far` (helper k13): what its script needs besides the generated run

At `%10` the twin `soundFarH` binds the pair of `needOrdEdit`, and `fun_induction` gives the two induction
hypotheses as `∀ (a b : NeedOrd), ..` where one of the two names is not used: `l2_rec` cannot fix it.  The
equation below drops a quantifier over `NeedOrd` that the body does not use.
-/

namespace Formalization
namespace Link

open SkaModel

theorem forall_needOrd_const {p : Prop} : (∀ _ : NeedOrd, p) ↔ p := ⟨fun h => h NeedOrd.none, fun h _ => h⟩

end Link
end Formalization

#print axioms Formalization.Link.forall_needOrd_const
