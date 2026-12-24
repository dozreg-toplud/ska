import core.Nock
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

/-! Definitions moved from `lemmas/Compiler/TreapList.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel

namespace Tr

variable {ν : Type}

/-- The pairs in the order of `~(tap by ...)`: right subtree, root, left
subtree. -/
def tapL : Tr ν → List (Nat × ν)
  | nil => []
  | node k v l r => tapL r ++ (k, v) :: tapL l

/-- The pairs in the order in which `~(rep by ...)` visits them: root, left
subtree, right subtree. -/
def pre : Tr ν → List (Nat × ν)
  | nil => []
  | node k v l r => (k, v) :: (pre l ++ pre r)

/-- The noun of a pair. -/
def pairNoun (f : ν → Noun) (x : Nat × ν) : Noun := C (A x.1) (f x.2)

theorem preorder_toNoun (f : ν → Noun) :
    ∀ t : Tr ν, preorder (t.toNoun f) = (t.pre).map (pairNoun f)
  | nil => rfl
  | node k v l r => by
    simp [toNoun, preorder, pre, preorder_toNoun f l, preorder_toNoun f r, pairNoun]

/-- The keys of the noun of a treap are atoms. -/
theorem Get_toNoun_atom (f : ν → Noun) :
    ∀ (t : Tr ν) {x w : Noun}, Get (t.toNoun f) x w → ∃ k, x = A k
  | nil, _, _, h => absurd h Get_atom
  | node k v l r, x, w, h => by
    simp only [toNoun] at h
    rw [Get_node] at h
    rcases h with ⟨rfl, _⟩ | h | h
    · exact ⟨k, rfl⟩
    · exact Get_toNoun_atom f l h
    · exact Get_toNoun_atom f r h

/-- A key whose lookup on a map is a unit is in the map. -/
theorem Get_of_getF {mug : Noun → Nat} {a k w : Noun} (h : IsMap mug a)
    (hg : getF mug k a = some (C (A 0) w)) : Get a k w := by
  by_cases hv : ∃ w', Get a k w'
  · obtain ⟨w', hw'⟩ := hv
    rw [getF_some h hw'] at hg
    simp only [Option.some.injEq, Noun.cell.injEq, true_and] at hg
    exact hg ▸ hw'
  · rw [getF_none h fun w' hw' => hv ⟨w', hw'⟩] at hg
    simp at hg

/-- The pairs of the noun of a treap that is a map are its lookups. -/
theorem Get_toNoun_iff {mug : Noun → Nat} (f : ν → Noun) (t : Tr ν) (h : IsMap mug (t.toNoun f))
    (x w : Noun) :
    Get (t.toNoun f) x w ↔ ∃ k v, x = A k ∧ t.get mug k = some v ∧ w = f v := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Get_toNoun_atom f t hg
    have e := getF_some h hg
    rw [getF_toNoun] at e
    cases hk : t.get mug k with
    | none => rw [hk] at e; simp [unitNoun] at e
    | some v =>
      rw [hk] at e
      simp only [unitNoun, Option.some.injEq, Noun.cell.injEq, true_and] at e
      exact ⟨k, v, rfl, hk, e.symm⟩
  · rintro ⟨k, v, rfl, hk, rfl⟩
    apply Get_of_getF h
    rw [getF_toNoun, hk]
    rfl

/-- A pair `(k, v)` is in a list of pairs whose nouns under every layout are
the pairs of the noun of `t` exactly when `t` looks `k` up to `v`. -/
theorem mem_of_nouns {mug : Noun → Nat} (t : Tr ν) (h : ∀ f : ν → Noun, IsMap mug (t.toNoun f))
    (L : List (Nat × ν)) (hL : ∀ f x, x ∈ L.map (pairNoun f) ↔ ∃ k w, x = C k w ∧ Get (t.toNoun f) k w)
    (k : Nat) (v : ν) : (k, v) ∈ L ↔ t.get mug k = some v := by
  classical
  let f : ν → Noun := fun x => if x = v then A 0 else A 1
  have sep : ∀ x, f x = f v → x = v := fun x e => by
    by_cases ex : x = v
    · exact ex
    · simp [f, ex] at e
  constructor
  · intro hm
    obtain ⟨k', w, e, hg⟩ := (hL f _).1 (List.mem_map_of_mem (f := pairNoun f) hm)
    obtain ⟨k'', v', rfl, hk, rfl⟩ := (Get_toNoun_iff f t (h f) _ _).1 hg
    simp only [pairNoun, Noun.cell.injEq, Noun.atom.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [hk, sep v' e.symm]
  · intro hk
    obtain ⟨y, hy, e⟩ := List.mem_map.1 ((hL f _).2 ⟨A k, f v, rfl,
      (Get_toNoun_iff f t (h f) _ _).2 ⟨k, v, rfl, hk, rfl⟩⟩)
    obtain ⟨k', v'⟩ := y
    simp only [pairNoun, Noun.cell.injEq, Noun.atom.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rw [← sep v' e]
    exact hy

end Tr

namespace TreapMap

variable {mug : Noun → Nat} {ν : Type}

/-- The pairs in the order of `~(tap by ...)`. -/
def tap (m : TreapMap mug ν) : List (Nat × ν) := m.1.tapL

/-- The pairs in the order in which `~(rep by ...)` visits them. -/
def rap (m : TreapMap mug ν) : List (Nat × ν) := m.1.pre

theorem mem_rap (m : TreapMap mug ν) (k : Nat) (v : ν) : (k, v) ∈ rap m ↔ get m k = some v :=
  Tr.mem_of_nouns m.1 m.2 m.1.pre (fun f x => by
    rw [← Tr.preorder_toNoun]; exact mem_preorder (m.2 f) x) k v

end TreapMap

/-- The keys of a treap, in the order in which `~(rep by ...)` visits them
(`+rep:by`, `$(a r.a, +<+.b $(a l.a, +<+.b (b n.a +<+.b)))`: the node, then
the left subtree, then the right). -/
instance : Comp.HoonMapKeys (TreapMap mugF) where
  keys m := (TreapMap.rap m).map Prod.fst
  mem_keys m k := by
    constructor
    · intro hk
      obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.1 hk
      show (TreapMap.get m k').isSome = true
      rw [(TreapMap.mem_rap m k' v).1 hm]
      rfl
    · intro hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
      exact List.mem_map.2 ⟨(k, v), (TreapMap.mem_rap m k v).2 hv, rfl⟩

end Compiler
end Formalization
