import lemmas.Link.StdLib
import lemmas.Run.Model.Ska.CompModel

/-!
# Facts of the compiler's MODEL that a side condition of a library link asks for (track LIB)

A library link with a side condition (`peg_l2`: no zero axis) is used by a caller's script where the model
supplies the condition.  The facts are here, about the model's own functions, with no Nock.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp

/-- **The model's `gep` never returns the axis 0**: its two results are `1` and `lowB ||| 2 ^ difWid`.  (The
second argument of `(peg at u.y)` in `+soft-rel`, `+soft-fits`: the side condition `1 ≤ b` of `peg_l2`.) -/
theorem gep_pos {a b y : Nat} (h : gep a b = some (some y)) : 1 ≤ y := by
  unfold gep at h
  simp only [] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp at h; omega)
    | (simp at h; subst h; exact Nat.le_trans Nat.one_le_two_pow Nat.right_le_or)

#print axioms gep_pos

end Link
end Formalization
