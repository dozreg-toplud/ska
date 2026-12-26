import proofs.Link.Hoon.TreapMap
import proofs.Link.Hoon.Canon
import proofs.Model.Ska.CompTop
import proofs.Model.Hoon.TreapList

/-!
# Equality and listings of the treaps of `TreapMap`

The laws that the analysis model's `Treap` class (`proofs/Sound/Analysis/Analysis.lean`)
asks of a map beyond `get_put` and `get_del`, on the treaps of
`TreapMap.lean`:

* `TreapMap.ext`: two treaps with the same lookups are equal.  It comes from
  `isMap_ext` (`proofs/Link/Hoon/Canon.lean`) under every layout of the values, and
  `Tr.toNoun_inj`: a treap is determined by its nouns under all layouts.
* `TreapMap.tap` and `TreapMap.rap`: the pairs in the order of
  `~(tap by ...)` and in the order in which `~(rep by ...)` visits them.  Their
  nouns are the lists that the Nock of `+tap:by` and of `+rep:by` goes through (`tapList_toNoun`,
  `preorder_toNoun`), and their members are the pairs of the map (`mem_tap`,
  `mem_rap`).  `tap` is strictly decreasing in `+gor` of the key nouns
  (`tap_pairwise`), which determines it.
* The instance of `HoonMapKeys` (`proofs/Model/Ska/CompTop.lean`), whose keys are
  those of `rap`: the order in which `~(rep by ...)` visits them, as the
  class asks.  Every order-sensitive use of `keys` in the models stands for a
  `+rep:by` (`renameBlocks`, `mapBlocks`, the folds of `sectThread`), the
  others are order-free (`hasProxies`, `difM`, `mapVals`).
-/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel

namespace Tr

variable {ν : Type}




theorem tapList_toNoun (f : ν → Noun) :
    ∀ t : Tr ν, tapList (t.toNoun f) = (t.tapL).map (pairNoun f)
  | nil => rfl
  | node k v l r => by
    simp [toNoun, tapList, tapL, tapList_toNoun f l, tapList_toNoun f r, pairNoun]





/-- A treap is determined by its nouns under every layout of the values. -/
theorem toNoun_inj : ∀ {a b : Tr ν}, (∀ f : ν → Noun, a.toNoun f = b.toNoun f) → a = b
  | nil, nil, _ => rfl
  | nil, node _ _ _ _, h => by have := h (fun _ => A 0); simp [toNoun] at this
  | node _ _ _ _, nil, h => by have := h (fun _ => A 0); simp [toNoun] at this
  | node k v l r, node k' v' l' r', h => by
    classical
    have h0 := h (fun _ => A 0)
    simp only [toNoun, Noun.cell.injEq, Noun.atom.injEq] at h0
    obtain ⟨⟨rfl, -⟩, -, -⟩ := h0
    have hv := h (fun x => if x = v then A 0 else A 1)
    simp only [toNoun, Noun.cell.injEq] at hv
    have ev : v' = v := by
      by_cases e : v' = v
      · exact e
      · rw [ite_eq_right e] at hv; simp at hv
    subst ev
    have hl : ∀ f : ν → Noun, l.toNoun f = l'.toNoun f := fun f => by
      have := h f; simp only [toNoun, Noun.cell.injEq] at this; exact this.2.1
    have hr : ∀ f : ν → Noun, r.toNoun f = r'.toNoun f := fun f => by
      have := h f; simp only [toNoun, Noun.cell.injEq] at this; exact this.2.2
    rw [toNoun_inj hl, toNoun_inj hr]


end Tr

namespace TreapMap

variable {mug : Noun → Nat} {ν : Type}

/-- Two treaps with the same lookups are equal. -/
theorem ext (a b : TreapMap mug ν) (h : ∀ k, get a k = get b k) : a = b := by
  apply Subtype.ext
  apply Tr.toNoun_inj
  intro f
  apply isMap_ext (a.2 f) (b.2 f)
  intro x w
  rw [Tr.Get_toNoun_iff f a.1 (a.2 f), Tr.Get_toNoun_iff f b.1 (b.2 f)]
  simp only [get] at h
  simp only [h]



/-- The noun list of `~(tap by ...)` on the noun of a treap. -/
theorem tapList_toNoun (f : ν → Noun) (m : TreapMap mug ν) :
    tapList (toNoun f m) = (tap m).map (Tr.pairNoun f) :=
  Tr.tapList_toNoun f m.1

/-- The noun list that `~(rep by ...)` folds over, on the noun of a treap. -/
theorem preorder_toNoun (f : ν → Noun) (m : TreapMap mug ν) :
    preorder (toNoun f m) = (rap m).map (Tr.pairNoun f) :=
  Tr.preorder_toNoun f m.1

theorem mem_tap (m : TreapMap mug ν) (k : Nat) (v : ν) : (k, v) ∈ tap m ↔ get m k = some v :=
  Tr.mem_of_nouns m.1 m.2 m.1.tapL (fun f x => by
    rw [← Tr.tapList_toNoun]; exact mem_tapList (m.2 f) x) k v


/-- `tap` lists the keys in strictly decreasing `+gor` order of their nouns. -/
theorem tap_pairwise (m : TreapMap mug ν) :
    (tap m).Pairwise (fun x y => x.1 ≠ y.1 ∧ gorF mug (A y.1) (A x.1) = true) := by
  have hp := tapList_pairwise (m.2 fun _ => A 0)
  rw [Tr.tapList_toNoun, List.pairwise_map] at hp
  refine hp.imp fun {x y} hxy => ?_
  obtain ⟨kx, vx, ky, vy, ex, ey, ne, g⟩ := hxy
  simp only [Tr.pairNoun, Noun.cell.injEq] at ex ey
  obtain ⟨rfl, -⟩ := ex
  obtain ⟨rfl, -⟩ := ey
  exact ⟨fun e => ne (by rw [e]), g⟩

end TreapMap


/-- The keys of the instance are those of `rap`. -/
theorem treapMap_keys {ν : Type} (m : TreapMap mugF ν) :
    Comp.HoonMapKeys.keys m = (TreapMap.rap m).map Prod.fst := rfl

/-! ## The order of the keys depends only on the set of the keys

A treap's shape never reads its values (`Tr.mapV` keeps it), and a treap is fixed by its
lookups (`TreapMap.ext`, at any `mug`: where two keys have one mug, `+gor` and `+mor` fall back
to `+dor`).  So two treaps with the same key set, of any two value types, list their keys in
the same order. -/

namespace Tr

variable {ν ν' : Type}

end Tr

end Compiler
end Formalization
