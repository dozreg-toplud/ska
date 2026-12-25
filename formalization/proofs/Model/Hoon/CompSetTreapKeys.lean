import core.Nock
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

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

/-- The noun of a tree as `+in` lays a set out: `[n l r]` at a node, `~` at the empty set. -/
def nodeNoun : Tr Unit → Noun
  | Tr.nil => A 0
  | Tr.node k _ l r => C (A k) (C (nodeNoun l) (nodeNoun r))

/-- The noun of a set: the pill's `+in` treap. -/
def setNoun (m : TSet) : Noun := nodeNoun m.1

end TSet

end Compiler
end Formalization
