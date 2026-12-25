import proofs.Link.Support.StdLib
import proofs.Link.Hoon.TreapSet
import proofs.Link.Hoon.TapIn
import proofs.Model.Ska.CompModel

/-!
# The pill's `(set @)` as an instance of `HoonSet`

A set is a `FinMap Nat Unit` (`CSet`), its noun is `FinMap.setNoun` with the key `k` encoded as the atom `k`:
the canonical treap, so the noun of a set is the noun of every treap with these members.  `toList` is the
pre-order of that noun (the order of `~(rep in s)`).
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.Ana Compiler

theorem map_cell_inj (z : Noun) : ∀ l1 l2 : List Noun,
    l1.map (fun n => C n z) = l2.map (fun n => C n z) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq, Noun.cell.injEq, and_true] at h
    rw [h.1, map_cell_inj z l1 l2 h.2]

theorem preorder_toMap : ∀ a : Noun, preorder (toMap a) = (preorder a).map (fun n => C n (A 0))
  | Noun.atom k => by simp [preorder]
  | Noun.cell n (Noun.atom k) => by simp [preorder]
  | Noun.cell n (Noun.cell l r) => by
    rw [toMap_node]
    simp only [preorder, preorder_toMap l, preorder_toMap r, List.map_cons, List.map_append]

/-- Atoms as treap keys: the key `k` is the atom `k`. -/
instance csTKeyNat : TKey Nat := ⟨A, fun _ _ h => by cases h; rfl⟩

/-- A `(set @)`: a finite set of atoms, laid out as the canonical treap. -/
abbrev CSet := FinMap Nat Unit

namespace CSet

theorem mem_keys (m : CSet) (x : Nat) : x ∈ m.rap.map Prod.fst ↔ m.1 x = some () := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, u⟩, h, rfl⟩
    exact (FinMap.mem_rap m k u).1 h
  · intro h
    exact ⟨(x, ()), (FinMap.mem_rap m x ()).2 h, rfl⟩

/-- The union. -/
noncomputable def uni (a b : CSet) : CSet :=
  ⟨fun k => if a.1 k = some () ∨ b.1 k = some () then some () else none, a.supp ++ b.supp,
    fun k h => by
      by_cases ha : a.1 k = some ()
      · exact List.mem_append_left _ (a.mem_supp (by rw [ha]; simp))
      · by_cases hb : b.1 k = some ()
        · exact List.mem_append_right _ (b.mem_supp (by rw [hb]; simp))
        · simp [ha, hb] at h⟩

theorem toNoun_empty : (FinMap.empty : CSet).setNoun = A 0 := by
  unfold FinMap.setNoun FinMap.toNoun
  generalize (FinMap.empty : CSet).supp = l
  induction l with
  | nil => rfl
  | cons k l ih => simpa [List.foldl, FinMap.step, FinMap.empty] using ih

end CSet

/-- The sets of `+comp` as canonical treaps. -/
noncomputable instance csHoonSet : HoonSet CSet where
  empty := FinMap.empty
  toList m := m.rap.map Prod.fst
  put m x := m.put x ()
  uni := CSet.uni
  isEmpty m := (m.rap.map Prod.fst).isEmpty
  small m := (m.rap.map Prod.fst).all (· == 1)
  toNoun m := m.setNoun
  mem_empty x := by rw [CSet.mem_keys]; simp [FinMap.empty]
  mem_put s x y := by
    rw [CSet.mem_keys, CSet.mem_keys]
    by_cases e : y = x <;> simp [FinMap.put, e]
  mem_uni a b y := by
    rw [CSet.mem_keys, CSet.mem_keys, CSet.mem_keys]
    by_cases ha : a.1 y = some () <;> by_cases hb : b.1 y = some () <;> simp [CSet.uni, ha, hb]
  isEmpty_iff s := List.isEmpty_iff
  small_iff s := by simp
  toNoun_empty := CSet.toNoun_empty

theorem cs_toList (m : CSet) : HoonSet.toList m = m.rap.map Prod.fst := rfl
theorem cs_toNoun (m : CSet) : HoonSet.toNoun m = m.setNoun := rfl

theorem cs_mem (m : CSet) (x : Nat) : x ∈ HoonSet.toList m ↔ m.1 x = some () := CSet.mem_keys m x

/-- The pre-order of `+rep:in` on the noun of a set is `toList`. -/
theorem cs_preorder (m : CSet) : preorder (HoonSet.toNoun m) = (HoonSet.toList m).map A := by
  apply map_cell_inj (A 0)
  rw [cs_toNoun, ← preorder_toMap, FinMap.toMap_setNoun, FinMap.preorder_toNoun, List.map_map,
    cs_toList, List.map_map]
  rfl

theorem cs_isSet (m : CSet) : IsSet mugF (HoonSet.toNoun m) := FinMap.isSet_setNoun m

end Link
end Formalization
