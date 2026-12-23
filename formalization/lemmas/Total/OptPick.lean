import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Mug

/-!
# The choice of `+alias`: the root of the set's treap, computable (track TOT, run thirty)

`+alias` takes a member of a set of registers as `n.res` (`%imm`) and `n.intersect` (`%con`): THE ROOT OF THE
SET'S TREAP.  A treap of `+in` is a heap in `+mor` order, so its root is the `+mor`-first member, a function of
the set alone.  `pickH l` is that member of the list `l`: the fold of "the `+mor`-first of two" over the list.

* `morN`: `+mor` on two registers (atoms), `morF mugF` of `lemmas/Run/Model/Hoon/MapModel.lean`;
* **`pickH_mem`**: it picks a member of a non-empty list (the `hpick` of every theorem about the pass);
* **`pickH_first`**: it is `+mor`-before every member; **`pickH_unique`**: a member that is `+mor`-before every
  other member is `pickH`; `pickH_ext`: it depends only on the members.

`lemmas/Total/OptPickRoot.lean` has the two readings on nouns: the root of an `IsSet mugF` noun with the members
of `l` is `pickH l`, and `pickH = Ana.pickR FinMap` (the choice of the old hand link of `+alias`).

Until run thirty the model of the poke had `fun l => l.headD 0` here: the head of the model's list, which is the
LAST register put in (`insN` of `OptAliasModel.lean`).  On a set of two the two choices can differ: the block of
`lemmas/Total/AuditOptPick.lean`, executed against the real `+alias`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.Hoon

/-- The key of `+mor` of a register: the mug of its mug. -/
def morKey (a : Nat) : Nat := mugF (A (mugF (A a)))

/-- `+mor` on two registers. -/
def morN (a b : Nat) : Bool := morF mugF (A a) (A b)

theorem morN_iff (a b : Nat) : morN a b = true ↔ morKey a < morKey b ∨ (morKey a = morKey b ∧ a ≤ b) := by
  unfold morN morF
  show (if morKey a = morKey b then dorF (A a) (A b) else decide (morKey a < morKey b)) = true ↔ _
  by_cases e : morKey a = morKey b
  · rw [if_pos e]
    show decide (a ≤ b) = true ↔ _
    simp only [decide_eq_true_eq]
    omega
  · rw [if_neg e]
    simp only [decide_eq_true_eq]
    omega

theorem morN_refl (a : Nat) : morN a a = true := (morN_iff a a).mpr (Or.inr ⟨rfl, Nat.le_refl a⟩)

theorem morN_total (a b : Nat) : morN a b = true ∨ morN b a = true := by
  rw [morN_iff, morN_iff]; omega

theorem morN_trans {a b c : Nat} (h1 : morN a b = true) (h2 : morN b c = true) : morN a c = true := by
  rw [morN_iff] at *; omega

theorem morN_antisymm {a b : Nat} (h1 : morN a b = true) (h2 : morN b a = true) : a = b := by
  rw [morN_iff] at *; omega

/-- The `+mor`-first of two registers. -/
def morMin (m y : Nat) : Nat := if morN m y then m else y

theorem morMin_left (m y : Nat) : morN (morMin m y) m = true := by
  unfold morMin
  by_cases h : morN m y = true
  · rw [if_pos h]; exact morN_refl m
  · rw [if_neg h]; exact (morN_total m y).resolve_left h

theorem morMin_right (m y : Nat) : morN (morMin m y) y = true := by
  unfold morMin
  by_cases h : morN m y = true
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact morN_refl y

theorem morMin_or (m y : Nat) : morMin m y = m ∨ morMin m y = y := by
  unfold morMin
  by_cases h : morN m y = true
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

/-- **The choice of `+alias`**: the root of the treap of the set of the list, its `+mor`-first member. -/
def pickH : List Nat → Nat
  | [] => 0
  | x :: l => l.foldl morMin x

theorem foldMin_spec : ∀ (l : List Nat) (x : Nat),
    (l.foldl morMin x = x ∨ l.foldl morMin x ∈ l) ∧ morN (l.foldl morMin x) x = true ∧
      ∀ y ∈ l, morN (l.foldl morMin x) y = true
  | [], x => ⟨Or.inl rfl, morN_refl x, fun _ h => by cases h⟩
  | y :: l, x => by
    obtain ⟨h1, h2, h3⟩ := foldMin_spec l (morMin x y)
    simp only [List.foldl_cons]
    refine ⟨?_, morN_trans h2 (morMin_left x y), fun z hz => ?_⟩
    · rcases h1 with h1 | h1
      · rcases morMin_or x y with e | e
        · exact Or.inl (h1.trans e)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (h1.trans e)))
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact morN_trans h2 (morMin_right x z)
      · exact h3 z hz

/-- **The choice picks a member** of a non-empty list. -/
theorem pickH_mem (l : List Nat) (hl : l ≠ []) : pickH l ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l =>
    rcases (foldMin_spec l x).1 with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ h

/-- **The choice is `+mor`-before every member.** -/
theorem pickH_first (l : List Nat) (y : Nat) (hy : y ∈ l) : morN (pickH l) y = true := by
  cases l with
  | nil => cases hy
  | cons x l =>
    obtain ⟨-, h2, h3⟩ := foldMin_spec l x
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h2
    · exact h3 y hy

/-- **A member that is `+mor`-before every other member is the choice.** -/
theorem pickH_unique {l : List Nat} {k : Nat} (hk : k ∈ l) (h : ∀ y ∈ l, y ≠ k → morN k y = true) :
    pickH l = k := by
  have hne : l ≠ [] := fun e => by rw [e] at hk; cases hk
  by_cases e : pickH l = k
  · exact e
  · exact morN_antisymm (pickH_first l k hk) (h _ (pickH_mem l hne) e)

/-- **The choice depends only on the members of the list.** -/
theorem pickH_ext {l l' : List Nat} (h : ∀ x, x ∈ l ↔ x ∈ l') : pickH l = pickH l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y l' => exact absurd ((h y).mpr List.mem_cons_self) (by simp)
  | cons x l =>
    have hne : x :: l ≠ [] := by simp
    exact pickH_unique ((h _).mpr (pickH_mem _ ((fun e => by rw [e] at h; exact absurd ((h x).mp List.mem_cons_self) (by simp)))))
      fun y hy _ => pickH_first l' y ((h y).mp hy)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.pickH_mem
#print axioms Formalization.SkaModel.Total.pickH_unique
#print axioms Formalization.SkaModel.Total.pickH_ext
