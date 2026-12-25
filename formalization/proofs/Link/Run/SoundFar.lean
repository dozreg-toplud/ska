import proofs.Model.Ska.Types

/-!
# `+sound-far`: what its script needs besides the generated run

At `%10` the restated function `soundFarH` binds the pair of `needOrdEdit`, and `fun_induction` gives the two induction
hypotheses as `∀ (a b : NeedOrd), ..` where one of the two names is not used: `link_rec` cannot fix it.  The
equation below drops a quantifier over `NeedOrd` that the body does not use.
-/

namespace Formalization
namespace Link

open SkaModel

theorem forall_needOrd_const {p : Prop} : (∀ _ : NeedOrd, p) ↔ p := ⟨fun h => h NeedOrd.none, fun h _ => h⟩

end Link
end Formalization
