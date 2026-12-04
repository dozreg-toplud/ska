import lemmas.Compiler.CompSet
import lemmas.Compiler.TreapList
import lemmas.Ska.ShapeCol

/-!
# A computable `(set @)` in the pill's order: `TSet` (track I20)

`CSet` (`Compiler/CompSet.lean`) is the set the theorems speak of: its `toList` is the pre-order
of the canonical treap, the order in which `+rep:in` folds.  It is not computable.  The list set
`LS` (`Ska/CompCall.lean`) is computable, and its `toList` is the order of the insertions, which
is NOT the treap's.  Where a fold over a set does not commute (`sureOfS`, the `+rep:in` of
`+inter1-to-inter2`: the looks `{2, 4}` give `[[%both this none] none]` in the order `2, 4` and
`[[this none] none]` in the order `4, 2`), a guard evaluated over `LS` tests another function than
the one the theorems are about.

`TSet` is the computable canonical treap (`TreapMap mugF Unit`, built by the model `putF` of
`+put:by` with the pill's `+mug`); its `toList` is the pre-order of that treap, and
**`ts_toList_cs`**: it is the `toList` of the `CSet` with the same members.  So a model evaluated
over `TSet` folds every set in the order of the theorems' `CSet`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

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

/-- The sets of `+comp` as computable canonical treaps: `toList` is the order of `+rep:in`. -/
instance tsHoonSet : HoonSet TSet where
  empty := TreapMap.empty
  toList := TSet.keys
  put m x := TreapMap.put m x ()
  uni a b := TSet.putAll a b.keys
  isEmpty m := m.keys.isEmpty
  small m := m.keys.all (· == 1)
  toNoun m := FinMap.unMap (TreapMap.toNoun (fun _ => A 0) m)
  mem_empty x := by rw [TSet.mem_keys]; simp [TreapMap.get, TreapMap.empty, Tr.get]
  mem_put s x y := by
    rw [TSet.mem_keys, TSet.mem_keys, TreapMap.get_put]
    by_cases e : y = x <;> simp [e]
  mem_uni a b y := TSet.mem_putAll _ _ _
  isEmpty_iff s := List.isEmpty_iff
  small_iff s := by simp
  toNoun_empty := rfl

theorem ts_toList (m : TSet) : HoonSet.toList m = (TreapMap.rap m).map Prod.fst := rfl

/-- The key of a pair noun. -/
def keyNat : Noun → Nat
  | Noun.cell (Noun.atom k) _ => k
  | _ => 0

/-- A computable treap and the theorems' set with the same members are ONE treap noun. -/
theorem ts_treap_cs (t : TSet) (c : CSet) (h : ∀ x, x ∈ HoonSet.toList t ↔ x ∈ HoonSet.toList c) :
    TreapMap.toNoun (fun _ => A 0) t = FinMap.toNoun (fun _ => A 0) c := by
  apply isMap_ext (t.2 _) (FinMap.isMap_toNoun _ c)
  intro k v
  rw [Tr.Get_toNoun_iff _ t.1 (t.2 _), FinMap.get_toNoun]
  constructor
  · rintro ⟨k', u, rfl, hg, rfl⟩
    exact ⟨k', (), (cs_mem c k').1 ((h k').1 ((TSet.mem_keys t k').2 hg)), rfl, rfl⟩
  · rintro ⟨k', u, hc, rfl, rfl⟩
    exact ⟨k', (), rfl, (TSet.mem_keys t k').1 ((h k').2 ((cs_mem c k').2 hc)), rfl⟩

/-- **The order of `TSet` is the order of `CSet`**: a computable treap and the theorems' set with
the same members list them in the same order (one canonical treap, `isMap_ext`). -/
theorem ts_toList_cs (t : TSet) (c : CSet) (h : ∀ x, x ∈ HoonSet.toList t ↔ x ∈ HoonSet.toList c) :
    HoonSet.toList t = HoonSet.toList c := by
  have en := ts_treap_cs t c h
  have ep := congrArg (fun n => (preorder n).map keyNat) en
  simp only [TreapMap.preorder_toNoun, FinMap.preorder_toNoun, List.map_map] at ep
  rw [ts_toList, cs_toList]
  have e1 : (keyNat ∘ Tr.pairNoun fun (_ : Unit) => A 0) = Prod.fst := by
    funext x; rfl
  have e2 : (keyNat ∘ fun (e : Nat × Unit) => C (Ana.TKey.enc e.1) (A 0)) = Prod.fst := by
    funext x; rfl
  rw [e1, e2] at ep
  exact ep

/-! ## The bridge from a guard over `TSet` to the theorems' `CSet` (track I21)

A model function is written over any `HoonSet`.  A map of sets that keeps the fold order and
commutes with `put`, `uni` and `empty` (`SetHom`) carries its run over one set to its run over the
other; `TSet.toCS` is such a map into `CSet` (`ts_hom`).  Proved here for the functions that take a
set and return none (`sureOfS_hom`).  NOT proved: the same for `runShape`, `lazeCollapse`,
`lazeMay`, whose arguments and results hold sets (`Laze S`, `GoalS S`, the state): that needs the
map of those types and one commutation lemma per definition of `Ska/RunShape.lean`. -/

/-- A map of sets that keeps the order of the fold and commutes with the operations. -/
structure SetHom {S T : Type} [HoonSet S] [HoonSet T] (φ : S → T) : Prop where
  toList : ∀ s, HoonSet.toList (φ s) = HoonSet.toList s
  empty : φ HoonSet.empty = HoonSet.empty
  put : ∀ s x, φ (HoonSet.put s x) = HoonSet.put (φ s) x
  uni : ∀ a b, φ (HoonSet.uni a b) = HoonSet.uni (φ a) (φ b)
  toNoun : ∀ s, HoonSet.toNoun (φ s) = HoonSet.toNoun s

theorem SetHom.isEmpty {S T : Type} [HoonSet S] [HoonSet T] {φ : S → T} (h : SetHom φ) (s : S) :
    HoonSet.isEmpty (φ s) = HoonSet.isEmpty s := by
  rw [Bool.eq_iff_iff, HoonSet.isEmpty_iff, HoonSet.isEmpty_iff, h.toList]

theorem SetHom.small {S T : Type} [HoonSet S] [HoonSet T] {φ : S → T} (h : SetHom φ) (s : S) :
    HoonSet.small (φ s) = HoonSet.small s := by
  rw [Bool.eq_iff_iff, HoonSet.small_iff, HoonSet.small_iff, h.toList]

/-- The members of a set built by `put`s. -/
theorem mem_foldl_put {S : Type} [HoonSet S] (l : List Nat) :
    ∀ (a : S) (y : Nat), y ∈ HoonSet.toList (l.foldl HoonSet.put a) ↔ y ∈ HoonSet.toList a ∨ y ∈ l := by
  induction l with
  | nil => intro a y; simp
  | cons x r ih =>
    intro a y
    show y ∈ HoonSet.toList (r.foldl HoonSet.put (HoonSet.put a x)) ↔ _
    rw [ih, HoonSet.mem_put]
    by_cases e : y = x <;> simp [e]

/-- The theorems' set with the members of a computable one. -/
noncomputable def TSet.toCS (t : TSet) : CSet := (HoonSet.toList t).foldl HoonSet.put HoonSet.empty

theorem TSet.mem_toCS (t : TSet) (x : Nat) : x ∈ HoonSet.toList t.toCS ↔ x ∈ HoonSet.toList t := by
  unfold TSet.toCS
  rw [mem_foldl_put]
  have := HoonSet.mem_empty (S := CSet) x
  simp [this]

/-- **`TSet.toCS` keeps the order and the operations**: a run over `TSet` and the run over the
images in `CSet` fold every set alike. -/
theorem ts_hom : SetHom TSet.toCS where
  toList t := (ts_toList_cs t t.toCS fun x => (TSet.mem_toCS t x).symm).symm
  empty := cs_ext fun x => by
    rw [TSet.mem_toCS]
    have h1 := HoonSet.mem_empty (S := TSet) x
    have h2 := HoonSet.mem_empty (S := CSet) x
    simp [h1, h2]
  put s x := cs_ext fun y => by
    rw [TSet.mem_toCS, HoonSet.mem_put, HoonSet.mem_put, TSet.mem_toCS]
  uni a b := cs_ext fun y => by
    rw [TSet.mem_toCS, HoonSet.mem_uni, HoonSet.mem_uni, TSet.mem_toCS, TSet.mem_toCS]
  toNoun t := (congrArg FinMap.unMap (ts_treap_cs t t.toCS fun x => (TSet.mem_toCS t x).symm)).symm

/-- `sureOfS` (the `+rep:in` of `+inter1-to-inter2`) reads a set through its fold only. -/
theorem sureOfS_hom {S T : Type} [HoonSet S] [HoonSet T] {φ : S → T} (h : SetHom φ)
    (ned : NeedOrd) (lok : S) (less : Cape) : sureOfS ned (φ lok) less = sureOfS ned lok less := by
  unfold sureOfS
  rw [h.toList]


end Compiler
end Formalization
