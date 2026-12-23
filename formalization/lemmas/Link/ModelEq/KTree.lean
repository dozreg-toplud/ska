import lemmas.Compiler.TreapKey
import lemmas.Compiler.TreapMap
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Ska.OptAliasPick

/-!
# The loop of `join-info` and `join-imms` on the treap (track L2M, run three)

```hoon
  ++  join-info
    |=  [a=(map @uvre info-reg) b=(map @uvre info-reg)]
    ^-  (map @uvre info-reg)
    |-  ^-  (map @uvre info-reg)
    ?~  b  ~
    ?~  a  ~
    ?:  =(a b)  a
    ?:  (mor p.n.a p.n.b)
      ?:  =(p.n.b p.n.a)
        %=  b
          n  [p.n.b (join-reg q.n.a q.n.b)]
          l  $(a l.a, b l.b)
          r  $(a r.a, b r.b)
        ==
      ?:  (gor p.n.b p.n.a)
        (~(uni by $(a l.a, r.b ~)) $(b r.b))
      (~(uni by $(a r.a, l.b ~)) $(b l.b))
    ?:  (gor p.n.a p.n.b)
      (~(uni by $(b l.b, r.a ~)) $(a r.a))
    (~(uni by $(b r.b, l.a ~)) $(a l.a))
```

`join-imms` (Hoon 9122) is the same loop; at the same key it has

```hoon
        =/  v  (~(int in q.n.a) q.n.b)
        =/  l  $(a l.a, b l.b)
        =/  r  $(a r.a, b r.b)
        ?:  =(~ v)  (~(uni by l) r)
        [[p.n.b v] l r]
```

Both follow the SHAPE of the two treaps (an equal subtree is returned as it is), so they are functions of the
trees, not of the lookups.  This file has

* `KTr κ ν`: a treap as a tree, keys of any encoded type (`TKey`), with its noun `KTr.toNoun`, its pairs
  (`Has`, `KeyIn`) and `+apt:by` stated on the tree (`Ok`; `isMap_iff`: it is `IsMap mugF` of the noun under
  every layout of the values).
* the bridge to the two containers of the pill link: a map of the driver, `FinMap κ ν`, has ONE tree
  (`treeOf`, read off its canonical noun: `treeOf_toNoun`, `treeOf_has`) and an `Ok` tree is the tree of its
  lookup (`KTr.fin`, `fin_toNoun`); a map of the compiler model, `TreapMap mugF ν`, IS a tree (`ofTr`,
  `toMap`).
* `uniK`: `+uni:by` as the tree of the union of the two lookups (`uniLaw_uniK`; this is how the library link
  `uniByT_l2` states `+uni:by`: any map with the lookups of the union).
* **`KTr.join uni jv`**: the loop above, branch by branch (`join_nil_right`, `join_nil_left`, `join_node`: its
  equations, as the Hoon has them).  It is defined through `joinF`, the same loop with a fuel (a recursion on
  the two trees by their sizes did not elaborate), given the fuel of the two trees; `joinF_fuel`: more fuel
  changes nothing.  `jv x y` is what the same-key branch does with the two values: `some (join-reg x y)` in
  `join-info`, and in `join-imms` the intersection or `none` when it is `~` (the `=(~ v)` branch).
* **`joinF_spec`**, `join_uniK`: on two `Ok` trees the product is `Ok`; each of its pairs is `jv x y` of the two
  values, or `x` itself when `x = y` (an equal subtree); every key of both is in it unless `jv x y = none`.

Only the search order (`+gor`, distinct keys) of the inputs is used for the pairs; the heap order (`+mor`)
keeps the product a map.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock Hoon Compiler SkaModel SkaModel.Ana

/-- A treap as a tree, with keys of any type. -/
inductive KTr (κ ν : Type) where
  | nil : KTr κ ν
  | node (k : κ) (v : ν) (l r : KTr κ ν) : KTr κ ν

namespace KTr

variable {κ ν : Type}

/-- The number of nodes. -/
def size : KTr κ ν → Nat
  | nil => 0
  | node _ _ l r => l.size + r.size + 1

/-- The pairs, in pre-order. -/
def pairs : KTr κ ν → List (κ × ν)
  | nil => []
  | node k v l r => (k, v) :: (l.pairs ++ r.pairs)

/-- The tree has the pair `[k v]`. -/
def Has (t : KTr κ ν) (k : κ) (v : ν) : Prop := (k, v) ∈ t.pairs

/-- The tree has the key `k`. -/
def KeyIn (t : KTr κ ν) (k : κ) : Prop := ∃ v, t.Has k v

theorem has_nil {k : κ} {v : ν} : ¬ (nil : KTr κ ν).Has k v := by simp [Has, pairs]

theorem has_node {k : κ} {v : ν} {l r : KTr κ ν} {k' : κ} {v' : ν} :
    (node k v l r).Has k' v' ↔ (k' = k ∧ v' = v) ∨ l.Has k' v' ∨ r.Has k' v' := by
  simp [Has, pairs]

theorem keyIn_nil {k : κ} : ¬ (nil : KTr κ ν).KeyIn k := fun ⟨_, h⟩ => has_nil h

theorem has_cutR {k : κ} {v : ν} {l r : KTr κ ν} {k' : κ} {x : ν} (h : (node k v l nil).Has k' x) :
    (node k v l r).Has k' x := by
  rcases has_node.1 h with e | h | h
  · exact has_node.2 (Or.inl e)
  · exact has_node.2 (Or.inr (Or.inl h))
  · exact absurd h has_nil

theorem has_cutL {k : κ} {v : ν} {l r : KTr κ ν} {k' : κ} {x : ν} (h : (node k v nil r).Has k' x) :
    (node k v l r).Has k' x := by
  rcases has_node.1 h with e | h | h
  · exact has_node.2 (Or.inl e)
  · exact absurd h has_nil
  · exact has_node.2 (Or.inr (Or.inr h))

/-! ## The noun, and `+apt:by` on the tree -/

section noun

variable [TKey κ]

/-- The noun of a tree, the keys encoded and the values laid out by `f`. -/
def toNoun (f : ν → Noun) : KTr κ ν → Noun
  | nil => A 0
  | node k v l r => C (C (TKey.enc k) (f v)) (C (l.toNoun f) (r.toNoun f))

/-- The pairs of the noun are the pairs of the tree, encoded. -/
theorem get_toNoun (f : ν → Noun) : ∀ (t : KTr κ ν) (kn vn : Noun),
    Get (t.toNoun f) kn vn ↔ ∃ k v, t.Has k v ∧ kn = TKey.enc k ∧ vn = f v
  | nil, kn, vn => by
    constructor
    · intro h; exact absurd h Get_atom
    · rintro ⟨k, v, h, -, -⟩; exact absurd h has_nil
  | node k v l r, kn, vn => by
    refine (Get_node (p := TKey.enc k) (q := f v) (l := l.toNoun f) (r := r.toNoun f)).trans ?_
    rw [get_toNoun f l, get_toNoun f r]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨k', v', h, rfl, rfl⟩ | ⟨k', v', h, rfl, rfl⟩)
      · exact ⟨k, v, has_node.2 (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩
      · exact ⟨k', v', has_node.2 (Or.inr (Or.inl h)), rfl, rfl⟩
      · exact ⟨k', v', has_node.2 (Or.inr (Or.inr h)), rfl, rfl⟩
    · rintro ⟨k', v', h, rfl, rfl⟩
      rcases has_node.1 h with ⟨rfl, rfl⟩ | h | h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨k', v', h, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨k', v', h, rfl, rfl⟩)

/-- **`+apt:by` on the tree**: a search tree in `+gor` and a heap in `+mor` of the encoded keys, the keys
distinct. -/
def Ok : KTr κ ν → Prop
  | nil => True
  | node k _ l r => l.Ok ∧ r.Ok ∧
      (∀ k', l.KeyIn k' → k' ≠ k ∧ gorF mugF (TKey.enc k') (TKey.enc k) = true ∧
        morF mugF (TKey.enc k) (TKey.enc k') = true) ∧
      (∀ k', r.KeyIn k' → k' ≠ k ∧ gorF mugF (TKey.enc k) (TKey.enc k') = true ∧
        morF mugF (TKey.enc k) (TKey.enc k') = true)

theorem ok_nil : (nil : KTr κ ν).Ok := trivial

/-- `Ok` is `IsMap mugF` of the noun, under every layout of the values. -/
theorem isMap_iff (f : ν → Noun) : ∀ t : KTr κ ν, IsMap mugF (t.toNoun f) ↔ t.Ok
  | nil => ⟨fun _ => trivial, fun _ => IsMap.nil⟩
  | node k v l r => by
    constructor
    · intro h
      have h' : IsMap mugF (Noun.cell (Noun.cell (TKey.enc k) (f v)) (Noun.cell (l.toNoun f) (r.toNoun f))) := h
      obtain ⟨hl, hr, hL, hR⟩ := IsMap_node h'
      refine ⟨(isMap_iff f l).1 hl, (isMap_iff f r).1 hr, fun k' ⟨w, hw⟩ => ?_, fun k' ⟨w, hw⟩ => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hL _ _ ((get_toNoun f l _ _).2 ⟨k', w, hw, rfl, rfl⟩)
        exact ⟨fun e => h1 (e ▸ rfl), h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := hR _ _ ((get_toNoun f r _ _).2 ⟨k', w, hw, rfl, rfl⟩)
        exact ⟨fun e => h1 (e ▸ rfl), h2, h3⟩
    · rintro ⟨hl, hr, hL, hR⟩
      refine IsMap.node ((isMap_iff f l).2 hl) ((isMap_iff f r).2 hr) (fun kn vn hg => ?_) (fun kn vn hg => ?_)
      · obtain ⟨k', v', hh, rfl, rfl⟩ := (get_toNoun f l _ _).1 hg
        obtain ⟨h1, h2, h3⟩ := hL k' ⟨v', hh⟩
        exact ⟨fun e => h1 (TKey.enc_inj _ _ e), h2, h3⟩
      · obtain ⟨k', v', hh, rfl, rfl⟩ := (get_toNoun f r _ _).1 hg
        obtain ⟨h1, h2, h3⟩ := hR k' ⟨v', hh⟩
        exact ⟨fun e => h1 (TKey.enc_inj _ _ e), h2, h3⟩

/-- The layout that tells `v` from every other value. -/
noncomputable def sep (v : ν) : ν → Noun := fun w => by classical exact if w = v then A 0 else A 1

theorem sep_eq {v w : ν} (h : sep v w = sep v v) : w = v := by
  classical
  unfold sep at h
  by_cases e : w = v
  · exact e
  · simp [e] at h

/-- A key has one value in an `Ok` tree. -/
theorem Has.unique {t : KTr κ ν} (ht : t.Ok) {k : κ} {v v' : ν} (h1 : t.Has k v) (h2 : t.Has k v') : v' = v := by
  have hm := (isMap_iff (sep v) t).2 ht
  have g1 := (get_toNoun (sep v) t _ _).2 ⟨k, v, h1, rfl, rfl⟩
  have g2 := (get_toNoun (sep v) t _ _).2 ⟨k, v', h2, rfl, rfl⟩
  exact sep_eq (Get.unique hm g2 g1)

theorem Ok.cutR {k : κ} {v : ν} {l r : KTr κ ν} (h : (node k v l r).Ok) : (node k v l nil).Ok :=
  ⟨h.1, trivial, h.2.2.1, fun _ hk => absurd hk keyIn_nil⟩

theorem Ok.cutL {k : κ} {v : ν} {l r : KTr κ ν} (h : (node k v l r).Ok) : (node k v nil r).Ok :=
  ⟨trivial, h.2.1, fun _ hk => absurd hk keyIn_nil, h.2.2.2⟩

/-- A pair of an `Ok` node, with the side it is on. -/
theorem has_node_ok {k : κ} {v : ν} {l r : KTr κ ν} (h : (node k v l r).Ok) {k' : κ} {x : ν}
    (hx : (node k v l r).Has k' x) :
    (k' = k ∧ x = v) ∨ (k' ≠ k ∧ gorF mugF (TKey.enc k') (TKey.enc k) = true ∧ l.Has k' x) ∨
      (k' ≠ k ∧ gorF mugF (TKey.enc k) (TKey.enc k') = true ∧ r.Has k' x) := by
  rcases has_node.1 hx with e | hl | hr
  · exact Or.inl e
  · obtain ⟨h1, h2, -⟩ := h.2.2.1 k' ⟨x, hl⟩
    exact Or.inr (Or.inl ⟨h1, h2, hl⟩)
  · obtain ⟨h1, h2, -⟩ := h.2.2.2 k' ⟨x, hr⟩
    exact Or.inr (Or.inr ⟨h1, h2, hr⟩)

theorem gor_absurd {k k' : κ} (hne : k ≠ k') (h1 : gorF mugF (TKey.enc k) (TKey.enc k') = true)
    (h2 : gorF mugF (TKey.enc k') (TKey.enc k) = true) : False :=
  hne (TKey.enc_inj _ _ (gorF_antisymm mugF h1 h2))

/-- A pair whose key is below the root in `+gor` is in the left subtree. -/
theorem has_left_of {k : κ} {v : ν} {l r : KTr κ ν} (h : (node k v l r).Ok) {k' : κ} {x : ν} (hne : k' ≠ k)
    (hg : gorF mugF (TKey.enc k') (TKey.enc k) = true) (hx : (node k v l r).Has k' x) : l.Has k' x := by
  rcases has_node_ok h hx with ⟨e, -⟩ | ⟨-, -, hl⟩ | ⟨-, g, -⟩
  · exact absurd e hne
  · exact hl
  · exact (gor_absurd hne hg g).elim

/-- A pair whose key is above the root in `+gor` is in the right subtree. -/
theorem has_right_of {k : κ} {v : ν} {l r : KTr κ ν} (h : (node k v l r).Ok) {k' : κ} {x : ν} (hne : k' ≠ k)
    (hg : gorF mugF (TKey.enc k) (TKey.enc k') = true) (hx : (node k v l r).Has k' x) : r.Has k' x := by
  rcases has_node_ok h hx with ⟨e, -⟩ | ⟨-, g, -⟩ | ⟨-, -, hr⟩
  · exact absurd e hne
  · exact (gor_absurd hne g hg).elim
  · exact hr

end noun

/-! ## A map of the driver: `FinMap κ ν` -/

section finmap

variable [TKey κ] [DecidableEq κ]

/-- The lookup of a tree: the first pair of the key. -/
def look (t : KTr κ ν) (k : κ) : Option ν := (t.pairs.find? fun p => decide (p.1 = k)).map Prod.snd

theorem look_some {t : KTr κ ν} (ht : t.Ok) (k : κ) (v : ν) : t.look k = some v ↔ t.Has k v := by
  unfold look
  cases hf : t.pairs.find? (fun p => decide (p.1 = k)) with
  | none =>
    constructor
    · intro h; cases h
    · intro h
      have := List.find?_eq_none.1 hf (k, v) h
      simp at this
  | some p =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [decide_eq_true_eq] at h2
    have h3 : t.Has k p.2 := by
      unfold Has
      rw [← h2]
      exact h1
    constructor
    · intro h
      have e : p.2 = v := Option.some.inj h
      rw [← e]
      exact h3
    · intro h
      have e : p.2 = v := Has.unique ht h h3
      show some p.2 = some v
      rw [e]

/-- **The map of the driver that a tree is**: its lookup. -/
def fin (t : KTr κ ν) : FinMap κ ν :=
  ⟨t.look, t.pairs.map Prod.fst, fun k h => by
    unfold look at h
    cases hf : t.pairs.find? (fun p => decide (p.1 = k)) with
    | none => rw [hf] at h; exact absurd rfl h
    | some p =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [decide_eq_true_eq] at h2
      exact List.mem_map.2 ⟨p, h1, h2⟩⟩

theorem fin_get {t : KTr κ ν} (ht : t.Ok) (k : κ) (v : ν) : (fin t).1 k = some v ↔ t.Has k v :=
  look_some ht k v

/-- The noun of the lookup of an `Ok` tree is the noun of the tree. -/
theorem fin_toNoun (f : ν → Noun) {t : KTr κ ν} (ht : t.Ok) : (fin t).toNoun f = t.toNoun f := by
  refine isMap_ext (FinMap.isMap_toNoun f _) ((isMap_iff f t).2 ht) fun kn vn => ?_
  rw [FinMap.get_toNoun, get_toNoun]
  constructor
  · rintro ⟨k, v, h, rfl, rfl⟩; exact ⟨k, v, (fin_get ht k v).1 h, rfl, rfl⟩
  · rintro ⟨k, v, h, rfl, rfl⟩; exact ⟨k, v, (fin_get ht k v).2 h, rfl, rfl⟩

/-- The tree that a map noun of `m` reads as. -/
noncomputable def ofNoun (m : FinMap κ ν) : Noun → KTr κ ν
  | Noun.cell (Noun.cell kn vn) (Noun.cell l r) =>
    match m.entry (Noun.cell kn vn) with
    | some (k, v) => node k v (ofNoun m l) (ofNoun m r)
    | none => nil
  | _ => nil

theorem ofNoun_toNoun (f : ν → Noun) (m : FinMap κ ν) {N : Noun} (h : IsMap mugF N) :
    (∀ kn vn, Get N kn vn → ∃ k v, m.1 k = some v ∧ kn = TKey.enc k) →
      (ofNoun m N).toNoun f = FinMap.relabel (FinMap.valOf f m) N := by
  induction h with
  | nil => intro _; rfl
  | @node p q l r hl hr hL hR ihl ihr =>
    intro hk
    obtain ⟨k, v, h1, rfl⟩ := hk _ _ Get.here
    have e : m.entry (Noun.cell (TKey.enc k) q) = some (k, v) := by
      simp [FinMap.entry, FinMap.decode?_enc, h1]
    have il := ihl fun kn vn hg => hk kn vn (Get.left hg)
    have ir := ihr fun kn vn hg => hk kn vn (Get.right hg)
    have ev : FinMap.valOf f m (TKey.enc k) q = f v := by
      simp [FinMap.valOf, FinMap.decode?_enc, h1]
    simp only [ofNoun, e, toNoun, FinMap.relabel, il, ir, ev]

/-- **The tree of a map of the driver**, read off its noun. -/
noncomputable def treeOf (m : FinMap κ ν) : KTr κ ν := ofNoun m (m.toNoun fun _ => A 0)

/-- The noun of the tree of `m` is the noun of `m`, under every layout. -/
theorem treeOf_toNoun (f : ν → Noun) (m : FinMap κ ν) : (treeOf m).toNoun f = m.toNoun f := by
  rw [FinMap.toNoun_relabel f m]
  exact ofNoun_toNoun f m (FinMap.isMap_toNoun _ m) fun kn vn hg => by
    obtain ⟨k, v, h1, rfl, -⟩ := (FinMap.get_toNoun _ m _ _).1 hg
    exact ⟨k, v, h1, rfl⟩

theorem treeOf_ok (m : FinMap κ ν) : (treeOf m).Ok :=
  (isMap_iff (fun _ => A 0) _).1 (by rw [treeOf_toNoun]; exact FinMap.isMap_toNoun _ m)

/-- The pairs of the tree of `m` are the pairs of `m`. -/
theorem treeOf_has (m : FinMap κ ν) (k : κ) (v : ν) : (treeOf m).Has k v ↔ m.1 k = some v := by
  constructor
  · intro h
    have g := (get_toNoun (sep v) (treeOf m) _ _).2 ⟨k, v, h, rfl, rfl⟩
    rw [treeOf_toNoun, FinMap.get_toNoun] at g
    obtain ⟨k', v', h1, e1, e2⟩ := g
    have ev : v' = v := sep_eq e2.symm
    rw [TKey.enc_inj _ _ e1, h1, ev]
  · intro h
    have g := (FinMap.get_toNoun (sep v) m _ _).2 ⟨k, v, h, rfl, rfl⟩
    rw [← treeOf_toNoun, get_toNoun] at g
    obtain ⟨k', v', h1, e1, e2⟩ := g
    have ev : v' = v := sep_eq e2.symm
    rw [TKey.enc_inj _ _ e1, ← ev]
    exact h1

/-- The union of two lookups, the second first (`+uni:by`: the values of `b` win). -/
noncomputable def uniF (a b : FinMap κ ν) : FinMap κ ν :=
  ⟨fun k => (b.1 k).orElse fun _ => a.1 k, a.supp ++ b.supp, fun k h => by
    by_cases hb : b.1 k = none
    · have h' : a.1 k ≠ none := fun e => h ((congrArg (fun o : Option ν => o.orElse fun _ => a.1 k) hb).trans e)
      exact List.mem_append_left _ (a.mem_supp h')
    · exact List.mem_append_right _ (b.mem_supp hb)⟩

/-- **`+uni:by` on trees**: the tree of the union of the two lookups. -/
noncomputable def uniK (x y : KTr κ ν) : KTr κ ν := treeOf (uniF (fin x) (fin y))

/-- What the loop asks of `+uni:by`: on maps a map, with the pairs of the second and the pairs of the first
under the keys the second has not. -/
structure UniLaw (uni : KTr κ ν → KTr κ ν → KTr κ ν) : Prop where
  ok : ∀ x y, x.Ok → y.Ok → (uni x y).Ok
  has : ∀ x y, x.Ok → y.Ok → ∀ k v, (uni x y).Has k v ↔ y.Has k v ∨ (x.Has k v ∧ ¬ y.KeyIn k)

theorem uniLaw_uniK : UniLaw (uniK : KTr κ ν → KTr κ ν → KTr κ ν) where
  ok x y _ _ := treeOf_ok _
  has x y hx hy k v := by
    unfold uniK
    rw [treeOf_has]
    show ((fin y).1 k).orElse (fun _ => (fin x).1 k) = some v ↔ _
    cases hb : (fin y).1 k with
    | none =>
      have hn : ¬ y.KeyIn k := fun ⟨w, hw⟩ => by rw [(fin_get hy k w).2 hw] at hb; cases hb
      show (fin x).1 k = some v ↔ _
      rw [fin_get hx]
      constructor
      · intro h; exact Or.inr ⟨h, hn⟩
      · rintro (h | ⟨h, -⟩)
        · exact absurd ⟨v, h⟩ hn
        · exact h
    | some w =>
      have hw := (fin_get hy k w).1 hb
      show some w = some v ↔ _
      constructor
      · intro h
        have e : w = v := Option.some.inj h
        rw [← e]
        exact Or.inl hw
      · rintro (h | ⟨-, hn⟩)
        · rw [Has.unique hy h hw]
        · exact absurd ⟨w, hw⟩ hn

/-- The noun of `uniK` is the noun of the union of the two lookups. -/
theorem uniK_toNoun (f : ν → Noun) (x y : KTr κ ν) : (uniK x y).toNoun f = (uniF (fin x) (fin y)).toNoun f :=
  treeOf_toNoun f _

end finmap

/-! ## A map of the compiler model: `TreapMap mugF ν` -/

section treapmap

attribute [local instance] SkaModel.Ana.tkeyNat

/-- The tree of a map of the compiler model. -/
def ofTr : Tr ν → KTr Nat ν
  | Tr.nil => nil
  | Tr.node k v l r => node k v (ofTr l) (ofTr r)

def toTr : KTr Nat ν → Tr ν
  | nil => Tr.nil
  | node k v l r => Tr.node k v (toTr l) (toTr r)

theorem ofTr_toTr : ∀ t : KTr Nat ν, ofTr (toTr t) = t
  | nil => rfl
  | node k v l r => by simp only [toTr, ofTr, ofTr_toTr l, ofTr_toTr r]

theorem toTr_ofTr : ∀ t : Tr ν, toTr (ofTr t) = t
  | Tr.nil => rfl
  | Tr.node k v l r => by simp only [toTr, ofTr, toTr_ofTr l, toTr_ofTr r]

theorem ofTr_toNoun (f : ν → Noun) : ∀ t : Tr ν, (ofTr t).toNoun f = t.toNoun f
  | Tr.nil => rfl
  | Tr.node k v l r => by
    simp only [ofTr, toNoun, Tr.toNoun, ofTr_toNoun f l, ofTr_toNoun f r]
    rfl

theorem toTr_toNoun (f : ν → Noun) (t : KTr Nat ν) : (toTr t).toNoun f = t.toNoun f := by
  rw [← ofTr_toNoun, ofTr_toTr]

theorem ofTr_ok (m : TreapMap mugF ν) : (ofTr m.1).Ok :=
  (isMap_iff (fun _ => A 0) _).1 (by rw [ofTr_toNoun]; exact m.2 _)

/-- The pairs of the tree of a map of the compiler model are its lookups. -/
theorem ofTr_has (m : TreapMap mugF ν) (k : Nat) (v : ν) : (ofTr m.1).Has k v ↔ HoonMap.get m k = some v := by
  show _ ↔ m.1.get mugF k = some v
  constructor
  · intro h
    have g := (get_toNoun (sep v) (ofTr m.1) _ _).2 ⟨k, v, h, rfl, rfl⟩
    rw [ofTr_toNoun, Tr.Get_toNoun_iff (sep v) m.1 (m.2 _)] at g
    obtain ⟨k', v', e1, h1, e2⟩ := g
    have ev : v' = v := sep_eq e2.symm
    have ek : k = k' := Noun.atom.inj e1
    rw [ek, h1, ev]
  · intro h
    have g := (Tr.Get_toNoun_iff (sep v) m.1 (m.2 _) (A k) (sep v v)).2 ⟨k, v, rfl, h, rfl⟩
    rw [← ofTr_toNoun, get_toNoun] at g
    obtain ⟨k', v', h1, e1, e2⟩ := g
    have ev : v' = v := sep_eq e2.symm
    have ek : k = k' := Noun.atom.inj e1
    rw [ek, ← ev]
    exact h1

/-- **An `Ok` tree as a map of the compiler model.** -/
def toMap (t : KTr Nat ν) (ht : t.Ok) : TreapMap mugF ν :=
  ⟨toTr t, fun f => by rw [toTr_toNoun]; exact (isMap_iff f t).2 ht⟩

theorem toMap_get (t : KTr Nat ν) (ht : t.Ok) (k : Nat) (v : ν) :
    HoonMap.get (toMap t ht) k = some v ↔ t.Has k v := by
  rw [← ofTr_has]
  show (ofTr (toTr t)).Has k v ↔ _
  rw [ofTr_toTr]

theorem toMap_toNoun (f : ν → Noun) (t : KTr Nat ν) (ht : t.Ok) : HoonMap.toNoun f (toMap t ht) = t.toNoun f :=
  toTr_toNoun f t

end treapmap

/-! ## The loop -/

section join

variable [TKey κ] [DecidableEq κ]

/-- `=(a b)` on trees. -/
noncomputable def eqb (a b : KTr κ ν) : Bool := by classical exact decide (a = b)

theorem eqb_iff {a b : KTr κ ν} : eqb a b = true ↔ a = b := by
  classical
  unfold eqb
  exact decide_eq_true_iff

/-- **The loop of `join-info` and `join-imms`**, branch by branch, with a fuel (the Hoon's loop has none: each
`$` is on fewer nodes, `join` below gives it enough).  `uni` is `+uni:by`; `jv x y` is the value at a key of
both roots (`none`: the key is dropped and the two inner products are united). -/
noncomputable def joinF (uni : KTr κ ν → KTr κ ν → KTr κ ν) (jv : ν → ν → Option ν) :
    Nat → KTr κ ν → KTr κ ν → KTr κ ν
  | 0, _, _ => nil
  | _ + 1, _, nil => nil
  | _ + 1, nil, node _ _ _ _ => nil
  | n + 1, node ka va la ra, node kb vb lb rb =>
    if eqb (node ka va la ra) (node kb vb lb rb) then node ka va la ra
    else if morF mugF (TKey.enc ka) (TKey.enc kb) then
      if kb = ka then
        match jv va vb with
        | some v => node kb v (joinF uni jv n la lb) (joinF uni jv n ra rb)
        | none => uni (joinF uni jv n la lb) (joinF uni jv n ra rb)
      else if gorF mugF (TKey.enc kb) (TKey.enc ka) then
        uni (joinF uni jv n la (node kb vb lb nil)) (joinF uni jv n (node ka va la ra) rb)
      else uni (joinF uni jv n ra (node kb vb nil rb)) (joinF uni jv n (node ka va la ra) lb)
    else if gorF mugF (TKey.enc ka) (TKey.enc kb) then
      uni (joinF uni jv n (node ka va la nil) lb) (joinF uni jv n ra (node kb vb lb rb))
    else uni (joinF uni jv n (node ka va nil ra) rb) (joinF uni jv n la (node kb vb lb rb))

/-- **The loop**, with the fuel of its two trees. -/
noncomputable def join (uni : KTr κ ν → KTr κ ν → KTr κ ν) (jv : ν → ν → Option ν) (a b : KTr κ ν) : KTr κ ν :=
  joinF uni jv (a.size + b.size + 1) a b

variable {uni : KTr κ ν → KTr κ ν → KTr κ ν} {jv : ν → ν → Option ν}

theorem joinF_nil_right (n : Nat) (a : KTr κ ν) : joinF uni jv (n + 1) a nil = nil := by
  cases a <;> rfl

theorem joinF_nil_left (n : Nat) (b : KTr κ ν) : joinF uni jv (n + 1) nil b = nil := by
  cases b <;> rfl

theorem joinF_node (n : Nat) (ka : κ) (va : ν) (la ra : KTr κ ν) (kb : κ) (vb : ν) (lb rb : KTr κ ν) :
    joinF uni jv (n + 1) (node ka va la ra) (node kb vb lb rb) =
      if eqb (node ka va la ra) (node kb vb lb rb) then node ka va la ra
      else if morF mugF (TKey.enc ka) (TKey.enc kb) then
        if kb = ka then
          match jv va vb with
          | some v => node kb v (joinF uni jv n la lb) (joinF uni jv n ra rb)
          | none => uni (joinF uni jv n la lb) (joinF uni jv n ra rb)
        else if gorF mugF (TKey.enc kb) (TKey.enc ka) then
          uni (joinF uni jv n la (node kb vb lb nil)) (joinF uni jv n (node ka va la ra) rb)
        else uni (joinF uni jv n ra (node kb vb nil rb)) (joinF uni jv n (node ka va la ra) lb)
      else if gorF mugF (TKey.enc ka) (TKey.enc kb) then
        uni (joinF uni jv n (node ka va la nil) lb) (joinF uni jv n ra (node kb vb lb rb))
      else uni (joinF uni jv n (node ka va nil ra) rb) (joinF uni jv n la (node kb vb lb rb)) := rfl

/-- More fuel than the nodes of the two trees changes nothing. -/
theorem joinF_fuel : ∀ (n m : Nat) (a b : KTr κ ν), a.size + b.size < n → a.size + b.size < m →
    joinF uni jv n a b = joinF uni jv m a b := by
  intro n
  induction n with
  | zero => intro m a b h; omega
  | succ n ih =>
    intro m a b hn hm
    cases m with
    | zero => omega
    | succ m =>
      cases b with
      | nil => rw [joinF_nil_right, joinF_nil_right]
      | node kb vb lb rb =>
        cases a with
        | nil => rw [joinF_nil_left, joinF_nil_left]
        | node ka va la ra =>
          simp only [size] at hn hm
          rw [joinF_node, joinF_node,
            ih m la lb (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m ra rb (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m la (node kb vb lb nil) (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m (node ka va la ra) rb (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m ra (node kb vb nil rb) (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m (node ka va la ra) lb (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m (node ka va la nil) lb (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m ra (node kb vb lb rb) (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m (node ka va nil ra) rb (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega)),
            ih m la (node kb vb lb rb) (by first | omega | (simp only [size]; omega)) (by first | omega | (simp only [size]; omega))]

theorem joinF_eq_join {n : Nat} {a b : KTr κ ν} (h : a.size + b.size < n) :
    joinF uni jv n a b = join uni jv a b :=
  joinF_fuel n _ a b h (Nat.lt_succ_self _)

theorem join_nil_right (a : KTr κ ν) : join uni jv a nil = nil := joinF_nil_right _ a

theorem join_nil_left (b : KTr κ ν) : join uni jv nil b = nil := joinF_nil_left _ b

/-- **The loop, as the Hoon has it** (no fuel): the equation of two nodes. -/
theorem join_node (ka : κ) (va : ν) (la ra : KTr κ ν) (kb : κ) (vb : ν) (lb rb : KTr κ ν) :
    join uni jv (node ka va la ra) (node kb vb lb rb) =
      if eqb (node ka va la ra) (node kb vb lb rb) then node ka va la ra
      else if morF mugF (TKey.enc ka) (TKey.enc kb) then
        if kb = ka then
          match jv va vb with
          | some v => node kb v (join uni jv la lb) (join uni jv ra rb)
          | none => uni (join uni jv la lb) (join uni jv ra rb)
        else if gorF mugF (TKey.enc kb) (TKey.enc ka) then
          uni (join uni jv la (node kb vb lb nil)) (join uni jv (node ka va la ra) rb)
        else uni (join uni jv ra (node kb vb nil rb)) (join uni jv (node ka va la ra) lb)
      else if gorF mugF (TKey.enc ka) (TKey.enc kb) then
        uni (join uni jv (node ka va la nil) lb) (join uni jv ra (node kb vb lb rb))
      else uni (join uni jv (node ka va nil ra) rb) (join uni jv la (node kb vb lb rb)) := by
  show joinF uni jv ((node ka va la ra).size + (node kb vb lb rb).size + 1) _ _ = _
  rw [joinF_node,
    joinF_eq_join (a := la) (b := lb) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := ra) (b := rb) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := la) (b := (node kb vb lb nil)) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := (node ka va la ra)) (b := rb) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := ra) (b := (node kb vb nil rb)) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := (node ka va la ra)) (b := lb) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := (node ka va la nil)) (b := lb) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := ra) (b := (node kb vb lb rb)) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := (node ka va nil ra)) (b := rb) (by first | omega | (simp only [size]; omega)),
    joinF_eq_join (a := la) (b := (node kb vb lb rb)) (by first | omega | (simp only [size]; omega))]

/-- **What the loop gives**: a map; each pair is `jv` of the two values, or the value itself where the two are
equal (an equal subtree); every key of both is there unless `jv` drops it. -/
structure JoinSpec (jv : ν → ν → Option ν) (a b r : KTr κ ν) : Prop where
  ok : r.Ok
  val : ∀ k v, r.Has k v → ∃ x y, a.Has k x ∧ b.Has k y ∧ (jv x y = some v ∨ (x = y ∧ v = x))
  key : ∀ k x y, a.Has k x → b.Has k y → r.KeyIn k ∨ jv x y = none

theorem JoinSpec.nilR (a : KTr κ ν) : JoinSpec jv a nil nil :=
  ⟨trivial, fun k v h => absurd h has_nil, fun k x y _ h => absurd h has_nil⟩

theorem JoinSpec.nilL (b : KTr κ ν) : JoinSpec jv nil b nil :=
  ⟨trivial, fun k v h => absurd h has_nil, fun k x y h _ => absurd h has_nil⟩

theorem JoinSpec.refl {a : KTr κ ν} (ha : a.Ok) : JoinSpec jv a a a :=
  ⟨ha, fun k v h => ⟨v, v, h, h, Or.inr ⟨rfl, rfl⟩⟩, fun k x y h _ => Or.inl ⟨x, h⟩⟩

/-- The union of the two inner products of a branch. -/
theorem JoinSpec.union (hu : UniLaw uni) {a b a1 b1 a2 b2 x y : KTr κ ν}
    (hx : JoinSpec jv a1 b1 x) (hy : JoinSpec jv a2 b2 y)
    (s1a : ∀ k v, a1.Has k v → a.Has k v) (s1b : ∀ k v, b1.Has k v → b.Has k v)
    (s2a : ∀ k v, a2.Has k v → a.Has k v) (s2b : ∀ k v, b2.Has k v → b.Has k v)
    (cover : ∀ k u w, a.Has k u → b.Has k w →
      (a1.Has k u ∧ b1.Has k w) ∨ (a2.Has k u ∧ b2.Has k w) ∨ jv u w = none) :
    JoinSpec jv a b (uni x y) where
  ok := hu.ok x y hx.ok hy.ok
  val k v h := by
    rcases (hu.has x y hx.ok hy.ok k v).1 h with h | ⟨h, -⟩
    · obtain ⟨u, w, h1, h2, h3⟩ := hy.val k v h
      exact ⟨u, w, s2a _ _ h1, s2b _ _ h2, h3⟩
    · obtain ⟨u, w, h1, h2, h3⟩ := hx.val k v h
      exact ⟨u, w, s1a _ _ h1, s1b _ _ h2, h3⟩
  key k u w ha hb := by
    rcases cover k u w ha hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · rcases hx.key k u w h1 h2 with ⟨v, hv⟩ | h
      · left
        by_cases hy' : y.KeyIn k
        · obtain ⟨v', hv'⟩ := hy'
          exact ⟨v', (hu.has x y hx.ok hy.ok k v').2 (Or.inl hv')⟩
        · exact ⟨v, (hu.has x y hx.ok hy.ok k v).2 (Or.inr ⟨hv, hy'⟩)⟩
      · exact Or.inr h
    · rcases hy.key k u w h1 h2 with ⟨v, hv⟩ | h
      · exact Or.inl ⟨v, (hu.has x y hx.ok hy.ok k v).2 (Or.inl hv)⟩
      · exact Or.inr h
    · exact Or.inr h

/-- The same key at both roots, the key dropped. -/
theorem JoinSpec.same_none (hu : UniLaw uni) {k : κ} {va vb : ν} {la ra lb rb L R : KTr κ ν}
    (ha : (node k va la ra).Ok) (hb : (node k vb lb rb).Ok) (hj : jv va vb = none) (hL : JoinSpec jv la lb L)
    (hR : JoinSpec jv ra rb R) : JoinSpec jv (node k va la ra) (node k vb lb rb) (uni L R) := by
  refine JoinSpec.union hu hL hR (fun _ _ h => has_node.2 (Or.inr (Or.inl h)))
    (fun _ _ h => has_node.2 (Or.inr (Or.inl h))) (fun _ _ h => has_node.2 (Or.inr (Or.inr h)))
    (fun _ _ h => has_node.2 (Or.inr (Or.inr h))) ?_
  intro k' u w hau hbw
  rcases has_node_ok ha hau with ⟨e1, e2⟩ | ⟨n1, g1, h1⟩ | ⟨n1, g1, h1⟩
  · rcases has_node_ok hb hbw with ⟨-, e3⟩ | ⟨n2, -, -⟩ | ⟨n2, -, -⟩
    · rw [e2, e3]
      exact Or.inr (Or.inr hj)
    · exact absurd e1 n2
    · exact absurd e1 n2
  · rcases has_node_ok hb hbw with ⟨e, -⟩ | ⟨-, -, h2⟩ | ⟨-, g2, -⟩
    · exact absurd e n1
    · exact Or.inl ⟨h1, h2⟩
    · exact (gor_absurd n1 g1 g2).elim
  · rcases has_node_ok hb hbw with ⟨e, -⟩ | ⟨-, g2, -⟩ | ⟨-, -, h2⟩
    · exact absurd e n1
    · exact (gor_absurd n1 g2 g1).elim
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- The same key at both roots, the key kept. -/
theorem JoinSpec.same_some {k : κ} {va vb v : ν} {la ra lb rb L R : KTr κ ν}
    (ha : (node k va la ra).Ok) (hb : (node k vb lb rb).Ok) (hj : jv va vb = some v) (hL : JoinSpec jv la lb L)
    (hR : JoinSpec jv ra rb R) : JoinSpec jv (node k va la ra) (node k vb lb rb) (node k v L R) := by
  refine ⟨⟨hL.ok, hR.ok, fun k' hk => ?_, fun k' hk => ?_⟩, fun k' w hw => ?_, fun k' u w hau hbw => ?_⟩
  · obtain ⟨w, hw⟩ := hk
    obtain ⟨x, y, h1, -, -⟩ := hL.val k' w hw
    exact ha.2.2.1 k' ⟨x, h1⟩
  · obtain ⟨w, hw⟩ := hk
    obtain ⟨x, y, h1, -, -⟩ := hR.val k' w hw
    exact ha.2.2.2 k' ⟨x, h1⟩
  · rcases has_node.1 hw with ⟨e1, e2⟩ | h | h
    · rw [e1, e2]
      exact ⟨va, vb, has_node.2 (Or.inl ⟨rfl, rfl⟩), has_node.2 (Or.inl ⟨rfl, rfl⟩), Or.inl hj⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := hL.val k' w h
      exact ⟨x, y, has_node.2 (Or.inr (Or.inl h1)), has_node.2 (Or.inr (Or.inl h2)), h3⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := hR.val k' w h
      exact ⟨x, y, has_node.2 (Or.inr (Or.inr h1)), has_node.2 (Or.inr (Or.inr h2)), h3⟩
  · rcases has_node_ok ha hau with ⟨e1, -⟩ | ⟨n1, g1, h1⟩ | ⟨n1, g1, h1⟩
    · exact Or.inl ⟨v, has_node.2 (Or.inl ⟨e1, rfl⟩)⟩
    · rcases has_node_ok hb hbw with ⟨e, -⟩ | ⟨-, -, h2⟩ | ⟨-, g2, -⟩
      · exact absurd e n1
      · rcases hL.key k' u w h1 h2 with ⟨z, hz⟩ | hn
        · exact Or.inl ⟨z, has_node.2 (Or.inr (Or.inl hz))⟩
        · exact Or.inr hn
      · exact (gor_absurd n1 g1 g2).elim
    · rcases has_node_ok hb hbw with ⟨e, -⟩ | ⟨-, g2, -⟩ | ⟨-, -, h2⟩
      · exact absurd e n1
      · exact (gor_absurd n1 g2 g1).elim
      · rcases hR.key k' u w h1 h2 with ⟨z, hz⟩ | hn
        · exact Or.inl ⟨z, has_node.2 (Or.inr (Or.inr hz))⟩
        · exact Or.inr hn

/-- **The loop on two maps.** -/
theorem joinF_spec (hu : UniLaw uni) (jv : ν → ν → Option ν) : ∀ (n : Nat) (a b : KTr κ ν),
    a.size + b.size < n → a.Ok → b.Ok → JoinSpec jv a b (joinF uni jv n a b) := by
  intro n
  induction n with
  | zero => intro a b hs; omega
  | succ n ih =>
    intro a b hs ha hb
    cases b with
    | nil => rw [joinF_nil_right]; exact JoinSpec.nilR a
    | node kb vb lb rb =>
      cases a with
      | nil => rw [joinF_nil_left]; exact JoinSpec.nilL _
      | node ka va la ra =>
        rw [joinF_node]
        simp only [size] at hs
        by_cases he : eqb (node ka va la ra) (node kb vb lb rb) = true
        · rw [if_pos he, ← eqb_iff.1 he]
          exact JoinSpec.refl ha
        rw [if_neg he]
        by_cases mo : morF mugF (TKey.enc ka) (TKey.enc kb) = true
        · rw [if_pos mo]
          by_cases e : kb = ka
          · subst e
            rw [if_pos rfl]
            have hL := ih la lb (by omega) ha.1 hb.1
            have hR := ih ra rb (by omega) ha.2.1 hb.2.1
            cases hj : jv va vb with
            | none => exact JoinSpec.same_none hu ha hb hj hL hR
            | some v => exact JoinSpec.same_some ha hb hj hL hR
          rw [if_neg e]
          by_cases g : gorF mugF (TKey.enc kb) (TKey.enc ka) = true
          · rw [if_pos g]
            refine JoinSpec.union hu (ih la (node kb vb lb nil) (by simp only [size]; omega) ha.1 hb.cutR)
              (ih (node ka va la ra) rb (by simp only [size]; omega) ha hb.2.1)
              (fun _ _ h => has_node.2 (Or.inr (Or.inl h))) (fun _ _ h => has_cutR h) (fun _ _ h => h)
              (fun _ _ h => has_node.2 (Or.inr (Or.inr h))) ?_
            intro k u w hau hbw
            rcases has_node_ok hb hbw with ⟨e1, e2⟩ | ⟨n2, g2, h2⟩ | ⟨n2, g2, h2⟩
            · exact Or.inl ⟨has_left_of ha (e1 ▸ e) (e1 ▸ g) hau, has_node.2 (Or.inl ⟨e1, e2⟩)⟩
            · have hne : k ≠ ka := fun ek => gor_absurd e g (ek ▸ g2)
              exact Or.inl ⟨has_left_of ha hne (gorF_trans mugF g2 g) hau, has_node.2 (Or.inr (Or.inl h2))⟩
            · exact Or.inr (Or.inl ⟨hau, h2⟩)
          · rw [if_neg g]
            have g' : gorF mugF (TKey.enc ka) (TKey.enc kb) = true := gorF_of_not mugF g
            refine JoinSpec.union hu (ih ra (node kb vb nil rb) (by simp only [size]; omega) ha.2.1 hb.cutL)
              (ih (node ka va la ra) lb (by simp only [size]; omega) ha hb.1)
              (fun _ _ h => has_node.2 (Or.inr (Or.inr h))) (fun _ _ h => has_cutL h) (fun _ _ h => h)
              (fun _ _ h => has_node.2 (Or.inr (Or.inl h))) ?_
            intro k u w hau hbw
            rcases has_node_ok hb hbw with ⟨e1, e2⟩ | ⟨n2, g2, h2⟩ | ⟨n2, g2, h2⟩
            · exact Or.inl ⟨has_right_of ha (e1 ▸ e) (e1 ▸ g') hau, has_node.2 (Or.inl ⟨e1, e2⟩)⟩
            · exact Or.inr (Or.inl ⟨hau, h2⟩)
            · have hne : k ≠ ka := fun ek => gor_absurd e (ek ▸ g2) g'
              exact Or.inl ⟨has_right_of ha hne (gorF_trans mugF g' g2) hau, has_node.2 (Or.inr (Or.inr h2))⟩
        · rw [if_neg mo]
          have hne : ka ≠ kb := fun h => mo (by rw [h]; exact morF_refl mugF _)
          by_cases g : gorF mugF (TKey.enc ka) (TKey.enc kb) = true
          · rw [if_pos g]
            refine JoinSpec.union hu (ih (node ka va la nil) lb (by simp only [size]; omega) ha.cutR hb.1)
              (ih ra (node kb vb lb rb) (by simp only [size]; omega) ha.2.1 hb)
              (fun _ _ h => has_cutR h) (fun _ _ h => has_node.2 (Or.inr (Or.inl h)))
              (fun _ _ h => has_node.2 (Or.inr (Or.inr h))) (fun _ _ h => h) ?_
            intro k u w hau hbw
            rcases has_node_ok ha hau with ⟨e1, e2⟩ | ⟨n1, g1, h1⟩ | ⟨n1, g1, h1⟩
            · exact Or.inl ⟨has_node.2 (Or.inl ⟨e1, e2⟩), has_left_of hb (e1 ▸ hne) (e1 ▸ g) hbw⟩
            · have hk : k ≠ kb := fun ek => gor_absurd hne g (ek ▸ g1)
              exact Or.inl ⟨has_node.2 (Or.inr (Or.inl h1)), has_left_of hb hk (gorF_trans mugF g1 g) hbw⟩
            · exact Or.inr (Or.inl ⟨h1, hbw⟩)
          · rw [if_neg g]
            have g' : gorF mugF (TKey.enc kb) (TKey.enc ka) = true := gorF_of_not mugF g
            refine JoinSpec.union hu (ih (node ka va nil ra) rb (by simp only [size]; omega) ha.cutL hb.2.1)
              (ih la (node kb vb lb rb) (by simp only [size]; omega) ha.1 hb)
              (fun _ _ h => has_cutL h) (fun _ _ h => has_node.2 (Or.inr (Or.inr h)))
              (fun _ _ h => has_node.2 (Or.inr (Or.inl h))) (fun _ _ h => h) ?_
            intro k u w hau hbw
            rcases has_node_ok ha hau with ⟨e1, e2⟩ | ⟨n1, g1, h1⟩ | ⟨n1, g1, h1⟩
            · exact Or.inl ⟨has_node.2 (Or.inl ⟨e1, e2⟩), has_right_of hb (e1 ▸ hne) (e1 ▸ g') hbw⟩
            · exact Or.inr (Or.inl ⟨h1, hbw⟩)
            · have hk : k ≠ kb := fun ek => gor_absurd hne (ek ▸ g1) g'
              exact Or.inl ⟨has_node.2 (Or.inr (Or.inr h1)), has_right_of hb hk (gorF_trans mugF g' g1) hbw⟩

/-- The loop with `+uni:by` as `uniK`, on two maps. -/
theorem join_uniK (jv : ν → ν → Option ν) {a b : KTr κ ν} (ha : a.Ok) (hb : b.Ok) :
    JoinSpec jv a b (join uniK jv a b) :=
  joinF_spec uniLaw_uniK jv _ a b (Nat.lt_succ_self _) ha hb

end join

end KTr

end Link
end Formalization

#print axioms Formalization.Link.KTr.joinF_spec
#print axioms Formalization.Link.KTr.join_node
#print axioms Formalization.Link.KTr.uniLaw_uniK
#print axioms Formalization.Link.KTr.treeOf_toNoun
#print axioms Formalization.Link.KTr.fin_toNoun
