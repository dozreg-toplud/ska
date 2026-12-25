import proofs.Link.Run.WalkGates
import proofs.Link.Molds.Soft

/-!
# `+mede`'s loop: the axes that its recursion passes to `+peg`

The loop of `+mede` (`medeLoopS`) asks `+peg` for `2 * x` and `2 * x + 1`; `+peg` crashes at `x = 0`, which the entry
`x = 1` excludes.  These are the values that the script of the bell reads.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

theorem pegF_two (x : Nat) : Hoon.pegF x 2 = x * 2 := by unfold Hoon.pegF; simp

theorem pegF_three (x : Nat) : Hoon.pegF x 3 = x * 2 + 1 := by unfold Hoon.pegF; simp

/-- The ops of a `%lax` need past the first, as the Nock builds them (one list for each part). -/
theorem laxTail_link (src g r : Nat) (h t : Need) : (laxWholeOps src g r h t).tail =
    Pole.imm (A 0) g :: ((flattenNeed h).map (fun x => Pole.imm (A 0) x) ++ (flattenNeed t).map (fun x => Pole.imm (A 0) x)) := by
  simp [laxWholeOps]

end Link
end Formalization
