import lemmas.Compiler.TreapList

/-!
# The computable `(set @)` in the pill's order, below the models' checks (tracks I20, I21)

`TSet` (the canonical treap with the pill's `+mug`), its members in fold order and `canonKeys`: the
members of a list, each once, in the order `+rep:in` / `+rep:by` folds the treap that holds them.
This file imports only `TreapList`, so that a container of a check file (`LS`, `FM` of
`Ska/CompCall.lean`, whose `toList` / `keys` are the order of the insertions) can be given the
pill's order at its definition: `toList s := canonKeys s.l`, `keys m := canonKeys m.ks`.  With
that one change every guard of the library that runs a model over `LS` / `FM` runs it in the order
of the theorems (measured on a scratch tree, report `track-I21`, section 2: all pass).  The `HoonSet`
instance of `TSet` and the link to `CSet` (`ts_toList_cs`, `ts_hom`) are in `Compiler/CompSetTreap.lean`.
-/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel SkaModel.Comp

/-- A `(set @)` as the computable canonical treap, with the pill's `+mug`. -/
abbrev TSet := TreapMap mugF Unit

namespace TSet

/-- The members in the order of `+rep:in`: the node, its left subtree, its right subtree. -/
def keys (m : TSet) : List Nat := (TreapMap.rap m).map Prod.fst

theorem mem_keys (m : TSet) (x : Nat) : x ∈ m.keys ↔ TreapMap.get m x = some () := by
  unfold keys
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, u⟩, h, rfl⟩
    exact (TreapMap.mem_rap m k u).1 h
  · intro h
    exact ⟨(x, ()), (TreapMap.mem_rap m x ()).2 h, rfl⟩

/-- The set with the members of a list added. -/
def putAll (a : TSet) (l : List Nat) : TSet := l.foldl (fun acc x => TreapMap.put acc x ()) a

theorem mem_putAll (l : List Nat) :
    ∀ (a : TSet) (y : Nat), y ∈ (putAll a l).keys ↔ y ∈ a.keys ∨ y ∈ l := by
  induction l with
  | nil => intro a y; simp [putAll]
  | cons x r ih =>
    intro a y
    show y ∈ (putAll (TreapMap.put a x ()) r).keys ↔ _
    rw [ih, mem_keys, mem_keys, TreapMap.get_put]
    by_cases e : y = x <;> simp [e]

/-- The set of a list. -/
def ofList (l : List Nat) : TSet := putAll TreapMap.empty l

end TSet

/-- The members of `l`, each once, in the pill's fold order. -/
def canonKeys (l : List Nat) : List Nat := (TSet.ofList l).keys

@[simp] theorem mem_canonKeys (l : List Nat) (y : Nat) : y ∈ canonKeys l ↔ y ∈ l := by
  unfold canonKeys TSet.ofList
  rw [TSet.mem_putAll, TSet.mem_keys]
  simp [TreapMap.get, TreapMap.empty, Tr.get]

theorem canonKeys_eq_nil (l : List Nat) : canonKeys l = [] ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons x r =>
      have : x ∈ canonKeys (x :: r) := (mem_canonKeys _ _).2 (by simp)
      rw [h] at this; cases this
  · rintro rfl; rfl

end Compiler
end Formalization
