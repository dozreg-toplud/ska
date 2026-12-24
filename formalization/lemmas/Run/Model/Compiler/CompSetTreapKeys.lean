import core.Nock
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Compiler/CompSetTreapKeys.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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

/-- The noun of a tree as `+in` lays a set out: `[n l r]` at a node, `~` at the empty set. -/
def nodeNoun : Tr Unit → Noun
  | Tr.nil => A 0
  | Tr.node k _ l r => C (A k) (C (nodeNoun l) (nodeNoun r))

/-- The noun of a set: the pill's `+in` treap. -/
def setNoun (m : TSet) : Noun := nodeNoun m.1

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
