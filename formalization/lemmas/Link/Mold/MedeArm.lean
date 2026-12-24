import lemmas.Link.Mold.WalkGates
import lemmas.Link.Mold.Soft

/-!
# `+mede`'s loop: the axes that its recursion passes to `+peg` (helper k18)

The loop of `+mede` (`medeLoopS`) asks `+peg` for `2 * x` and `2 * x + 1`; `+peg` crashes at `x = 0`, which the entry
`x = 1` excludes.  These are the values that the script of the bell reads.
-/

namespace Formalization
namespace Link

theorem pegF_two (x : Nat) : Hoon.pegF x 2 = x * 2 := by unfold Hoon.pegF; simp

theorem pegF_three (x : Nat) : Hoon.pegF x 3 = x * 2 + 1 := by unfold Hoon.pegF; simp

end Link
end Formalization

#print axioms Formalization.Link.pegF_two
#print axioms Formalization.Link.pegF_three
