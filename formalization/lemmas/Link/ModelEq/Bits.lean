import lemmas.Run.Model.Hoon.Bits

/-!
# Facts of the library's model that a link's side conditions ask for (track L2M)

`+gep` computes `(sub (met 0 b) (met 0 a))` after the test `(lth b a)` failed: `sub_l2` asks `met 0 a ≤ met 0 b`
(`metF_mono`).  `if_lt_of_le` settles the model's test `b < a` in that case.
-/

namespace Formalization
namespace Link

/-- `(met 0 a)` grows with `a`. -/
theorem metF_mono (a b : Nat) (h : a ≤ b) : Hoon.metF 0 a ≤ Hoon.metF 0 b := by
  induction b using Nat.strongRecOn generalizing a with
  | _ b ih =>
    by_cases ha : a = 0
    · subst ha; rw [Hoon.metF.eq_1 0 0]; simp
    · have hb : b ≠ 0 := by omega
      rw [Hoon.metF.eq_1 0 a, Hoon.metF.eq_1 0 b]
      simp only [ha, hb, dite_false, ↓reduceDIte]
      have := ih (b / 2 ^ 2 ^ 0) (Nat.div_lt_self (by omega) (by decide)) (a / 2 ^ 2 ^ 0)
        (Nat.div_le_div_right h)
      omega

/-- A test `b < a` of the model's hypothesis in the case `a ≤ b`: `simp` writes the case's hypothesis `¬b < a` as
`a ≤ b`, after which it no longer settles the `if` (the loop of `+gep` then splits the same test for ever). -/
theorem if_lt_of_le {α : Sort _} {a b : Nat} (x y : α) (h : a ≤ b) : (if b < a then x else y) = y :=
  if_neg (Nat.not_lt.mpr h)

end Link
end Formalization

#print axioms Formalization.Link.metF_mono
#print axioms Formalization.Link.if_lt_of_le
