import lemmas.Link.L2Base

/-!
# A binder that nothing fixes, in the induction hypothesis of `bakeGo` (helper k12)

The loop of `+bake-need` (Hoon line 3779, model `bakeGo`, `lemmas/Run/Model/Ska/BakeNeed.lean`) makes its second
recursive call on the list of the first call's result only.  The induction hypothesis of that call quantifies over
the whole first result, a need and a list.  Once the binds are taken apart, the need is a binder that occurs
nowhere, and `l2_rec` cannot fix it.  The equation below drops such a binder; a script names it in an alternative.
-/

namespace Formalization
namespace Link

open SkaModel.Comp

/-- A quantifier over a need that the body does not mention is the body. -/
theorem k12_forall_need_drop {p : Prop} : (Need → p) ↔ p := ⟨fun h => h Need.none, fun h _ => h⟩

end Link
end Formalization

#print axioms Formalization.Link.k12_forall_need_drop
