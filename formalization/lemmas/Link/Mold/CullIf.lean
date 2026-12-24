import lemmas.Link.Mold.CullSt

/-!
# `+cull` of `+ska-callgraph`: the fold behind the test (helper k29)

`cullEndO` keeps the test `=(~ dead)` in front of the fold over the dead members.  When the run reaches the `rep`,
the test is decided in the context, and the equation of the model still holds its `if`; `repIn_l2` wants the
equation of the fold.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

theorem else_eq {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : (if c then a else b) = r) (hc : ¬c) : b = r :=
  (if_neg hc).symm.trans h

end Link
end Formalization

#print axioms Formalization.Link.else_eq
