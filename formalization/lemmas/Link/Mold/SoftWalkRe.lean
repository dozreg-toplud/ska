import lemmas.Link.Mold.SoftWalk

/-!
# `+soft-walk-emit`: the register that is fresh or kept (helper k23)

`=^  ph  gen  ?.((need-has-none h) [rh gen] re)`: in the model `if needHasNone h then re else pure rh`.  The script opens
the model's hypotheses before the run has decided the test; `re_if` gives the value and the state of the step with the
test inside, so nothing is left to open after the split.
-/

namespace Formalization
namespace Link

open SkaModel SkaModel.Comp

theorem re_if {Map : Type → Type} [HoonMap Map] (c : Bool) (r : Nat) (g : Gen Map) :
    (if c = true then re else pure r : CM Map Nat) g
      = some (if c = true then g.re else r, { g with re := if c = true then g.re + 1 else g.re }) := by
  cases c <;> rfl

end Link
end Formalization

#print axioms Formalization.Link.re_if
