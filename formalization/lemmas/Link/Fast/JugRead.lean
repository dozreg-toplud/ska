import lemmas.Link.State.JugLaws
import lemmas.Compiler.OvumMoldFast

/-!
# Reading a map, a set, a jug off its noun (track FAST, run one, 2026-12-24)

The registrations of the model (`Total.Regs`) hold NOUNS (`root`, `core`, `batt`, `arms`), and `pend.jets` is a
noun of the frame.  The rows of the pill link speak of typed treaps (`FinMap`) and their nouns.  Here is the way
back from a noun with the Hoon's invariant to the treap it is the noun of:

* `readMap f n`, **`readMap_toNoun`**: a map noun (`IsMap mugF`) whose pairs are encoded keys and `f`-values is
  the noun of a `FinMap` (chosen classically; unique by the injectivity of the encoders, not needed here);
* `readSet n`, **`readSet_setNoun`**: the same for a set (`IsSet mugF`);
* **`exists_jug`**: a jug (`Total.JugOK`) whose members are encoded `ν` is the noun of a
  `FinMap Noun (FinMap ν Unit)`; `exists_jugSock`: the jug `core` of registrations with `Total.RGN`
  (`(jug path sock)`: every template is the noun of a sock, clause `tems`);
* **`jugNoun_jugOf`**: THE ROUND TRIP that `JugLaws.lean` left out: `Jug.jugNoun (Jug.jugOf n) = n` for a jug
  `n`.  `Jug.pendNext` is written with `jugOf`, so this is what ties the Nock's product (the noun of a treap) to
  the frame's function of the nouns.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace Link
namespace Fast

open Nock Hoon Compiler SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Total
open Formalization.SkaModel.Jug

/-! ## The nodes of a map and of a set -/

/-- A pair of a map noun is one of its nodes. -/
theorem get_mem_nodes {a k v : Noun} (h : Get a k v) : C k v ∈ nodes a := by
  induction h with
  | here => simp [nodes]
  | left _ ih => simp [nodes, ih]
  | right _ ih => simp [nodes, ih]

/-- A node of a map is a pair of it. -/
theorem mem_nodes_get {a : Noun} (h : IsMap mugF a) : ∀ {x : Noun}, x ∈ nodes a → ∃ k v, x = C k v ∧ Get a k v := by
  induction h with
  | nil => intro x hx; simp [nodes] at hx
  | @node p q l r hl hr _ _ ihl ihr =>
    intro x hx
    simp only [nodes, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨p, q, rfl, Get.here⟩
    · obtain ⟨k, v, rfl, hg⟩ := ihl hx
      exact ⟨k, v, rfl, Get.left hg⟩
    · obtain ⟨k, v, rfl, hg⟩ := ihr hx
      exact ⟨k, v, rfl, Get.right hg⟩

/-- The nodes of a set noun are the keys of its map. -/
theorem mem_nodes_toMap : ∀ (a x : Noun), x ∈ nodes a ↔ ∃ q, Get (toMap a) x q
  | Noun.atom n, x => by
    simp only [nodes, List.not_mem_nil, false_iff]
    rintro ⟨q, h⟩
    exact Get_atom h
  | Noun.cell n (Noun.atom k), x => by
    simp only [nodes, List.not_mem_nil, false_iff]
    rintro ⟨q, h⟩
    rw [show toMap (Noun.cell n (Noun.atom k)) = C n (A k) from toMap_cell_atom n k] at h
    cases h
  | Noun.cell n (Noun.cell l r), x => by
    have ihl := mem_nodes_toMap l x
    have ihr := mem_nodes_toMap r x
    rw [show toMap (Noun.cell n (Noun.cell l r)) = C (C n (A 0)) (C (toMap l) (toMap r)) from toMap_node n l r]
    simp only [nodes, List.mem_cons, List.mem_append, ihl, ihr]
    constructor
    · rintro (rfl | ⟨q, h⟩ | ⟨q, h⟩)
      · exact ⟨A 0, Get.here⟩
      · exact ⟨q, Get.left h⟩
      · exact ⟨q, Get.right h⟩
    · rintro ⟨q, h⟩
      rcases Get_node.mp h with ⟨rfl, -⟩ | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨q, h⟩)
      · exact Or.inr (Or.inr ⟨q, h⟩)

/-- The nodes of a set noun are its members. -/
theorem mem_nodes_has (a x : Noun) : x ∈ nodes a ↔ Has a x := by
  rw [mem_nodes_toMap]
  constructor
  · rintro ⟨q, h⟩
    have e := Get_toMap h
    subst e
    exact h
  · intro h
    exact ⟨A 0, h⟩

/-! ## A map noun is the noun of a treap -/

section Read

variable {κ ν : Type} [TKey κ]

/-- The key that a node of a map noun encodes, if it encodes one. -/
noncomputable def nodeKey (x : Noun) : Option κ :=
  match x with
  | Noun.cell kn _ => FinMap.decode? kn
  | Noun.atom _ => none

open Classical in
/-- **The treap that a map noun reads as**, its values laid out by `f`: at `k` a value whose noun stands under the
noun of `k`. -/
noncomputable def readMap (f : ν → Noun) (n : Noun) : FinMap κ ν :=
  ⟨fun k => if h : ∃ v, Get n (TKey.enc k) (f v) then some (Classical.choose h) else none,
    (nodes n).filterMap nodeKey, fun k hk => by
      by_cases h : ∃ v, Get n (TKey.enc k) (f v)
      · obtain ⟨v, hv⟩ := h
        exact List.mem_filterMap.mpr ⟨C (TKey.enc k) (f v), get_mem_nodes hv, FinMap.decode?_enc k⟩
      · exact absurd (dif_neg h) hk⟩

theorem readMap_some {f : ν → Noun} {n : Noun} {k : κ} {v : ν} (h : (readMap f n).1 k = some v) :
    Get n (TKey.enc k) (f v) := by
  classical
  have h' : (if h : ∃ v, Get n (TKey.enc k) (f v) then some (Classical.choose h) else none) = some v := h
  by_cases hx : ∃ v, Get n (TKey.enc k) (f v)
  · rw [dif_pos hx] at h'
    cases h'
    exact Classical.choose_spec hx
  · rw [dif_neg hx] at h'
    cases h'

theorem readMap_of_get {f : ν → Noun} {n : Noun} {k : κ} {v : ν} (h : Get n (TKey.enc k) (f v)) :
    ∃ v', (readMap f n).1 k = some v' ∧ Get n (TKey.enc k) (f v') := by
  classical
  have hx : ∃ v, Get n (TKey.enc k) (f v) := ⟨v, h⟩
  refine ⟨Classical.choose hx, ?_, Classical.choose_spec hx⟩
  show (if h : ∃ v, Get n (TKey.enc k) (f v) then some (Classical.choose h) else none) = _
  rw [dif_pos hx]

/-- **A map noun whose pairs are encoded keys and `f`-values is the noun of the treap it reads as.** -/
theorem readMap_toNoun (f : ν → Noun) {n : Noun} (hm : IsMap mugF n)
    (hall : ∀ kn vn, Get n kn vn → ∃ (k : κ) (v : ν), kn = TKey.enc k ∧ vn = f v) :
    (readMap (κ := κ) f n).toNoun f = n := by
  refine isMap_ext (FinMap.isMap_toNoun f _) hm fun kn vn => ?_
  rw [FinMap.get_toNoun]
  constructor
  · rintro ⟨k, v, h, rfl, rfl⟩
    exact readMap_some h
  · intro hg
    obtain ⟨k, v, rfl, rfl⟩ := hall kn vn hg
    obtain ⟨v', h1, h2⟩ := readMap_of_get hg
    exact ⟨k, v', h1, rfl, Get.unique hm hg h2⟩

/-- The set that a set noun reads as. -/
noncomputable def readSet (n : Noun) : FinMap κ Unit := readMap (fun _ => A 0) (toMap n)

/-- **A set noun whose members are encoded keys is the noun of the set it reads as.** -/
theorem readSet_setNoun {n : Noun} (hs : IsSet mugF n) (hall : ∀ x, Has n x → ∃ k : κ, x = TKey.enc k) :
    (readSet (κ := κ) n).setNoun = n := by
  refine isSet_ext (FinMap.isSet_setNoun _) hs fun x => ?_
  rw [FinMap.has_setNoun]
  constructor
  · rintro ⟨k, h, rfl⟩
    exact readMap_some (f := fun _ : Unit => A 0) h
  · intro hx
    obtain ⟨k, rfl⟩ := hall x hx
    obtain ⟨u, h1, -⟩ := readMap_of_get (κ := κ) (f := fun _ : Unit => A 0) (v := ()) hx
    exact ⟨k, h1, rfl⟩

end Read

/-! ## Jugs -/

/-- **A jug whose members are encoded `ν` is the noun of a typed jug.** -/
theorem exists_jug {ν : Type} [TKey ν] {n : Noun} (h : JugOK n)
    (hall : ∀ k s x, Get n k s → Has s x → ∃ v : ν, x = TKey.enc v) :
    ∃ a : FinMap Noun (FinMap ν Unit), a.toNoun FinMap.setNoun = n := by
  refine ⟨readMap FinMap.setNoun n, readMap_toNoun FinMap.setNoun h.1 fun kn vn hg => ?_⟩
  exact ⟨kn, readSet vn, rfl, (readSet_setNoun (h.2 kn vn hg) (fun x hx => hall kn vn x hg hx)).symm⟩

/-- A jug is the noun of a jug of nouns. -/
theorem exists_jugN {n : Noun} (h : JugOK n) : ∃ a : FinMap Noun (FinMap Noun Unit), a.toNoun FinMap.setNoun = n :=
  exists_jug h fun _ _ x _ _ => ⟨x, rfl⟩

/-- **The jug `core` of registrations with the invariant is the noun of a `(jug path sock)`.** -/
theorem exists_jugSock {r : Regs} (h : RGN r) :
    ∃ a : FinMap Noun (FinMap Sock Unit), a.toNoun FinMap.setNoun = r.core :=
  exists_jug h.core fun k s x hg hx => by
    obtain ⟨t, ht, -, -⟩ := h.tems k s x hg hx
    exact ⟨t, (FastM.sockOfNoun?_some ht).symm⟩

/-! ## The round trip of `jugOf` -/

/-- The fold of `setOf`. -/
theorem get_setFold (x : Noun) : ∀ (l : List Noun) (s : FinMap Noun Unit),
    Treap.get (l.foldl (fun s y => Treap.put s y ()) s) x = some () ↔ Treap.get s x = some () ∨ x ∈ l
  | [], s => by simp
  | y :: l, s => by
    rw [List.foldl_cons, get_setFold x l, Treap.get_put]
    by_cases h : x = y
    · subst h
      simp
    · simp [h]

/-- The members of `setOf n` are the nodes of `n`. -/
theorem get_setOf (n x : Noun) : Treap.get (setOf n) x = some () ↔ x ∈ nodes n := by
  unfold setOf
  rw [get_setFold]
  simp [Treap.get_empty]

/-- **The set that a set noun reads as, written back, is the noun.** -/
theorem setNoun_setOf {n : Noun} (h : IsSet mugF n) : FinMap.setNoun (setOf n) = n := by
  refine isSet_ext (FinMap.isSet_setNoun _) h fun x => ?_
  rw [FinMap.has_setNoun, ← mem_nodes_has]
  constructor
  · rintro ⟨k, hk, e⟩
    have e' : x = k := e
    subst e'
    exact (get_setOf n x).mp hk
  · intro hx
    exact ⟨x, (get_setOf n x).mpr hx, rfl⟩

/-- The step of the fold of `jugOf`. -/
noncomputable def jugStep (a : FinMap Noun (FinMap Noun Unit)) (x : Noun) : FinMap Noun (FinMap Noun Unit) :=
  match x with
  | Noun.cell k v => Treap.put a k (setOf v)
  | _ => a

theorem jugOf_eq (n : Noun) : jugOf n = (nodes n).foldl jugStep Treap.empty := rfl

/-- What the fold of `jugOf` holds comes from the start or from a node. -/
theorem get_jugFold_some (k : Noun) (s : FinMap Noun Unit) : ∀ (l : List Noun) (a : FinMap Noun (FinMap Noun Unit)),
    Treap.get (l.foldl jugStep a) k = some s → Treap.get a k = some s ∨ ∃ v, C k v ∈ l ∧ s = setOf v
  | [], a, h => Or.inl h
  | x :: l, a, h => by
    rw [List.foldl_cons] at h
    rcases get_jugFold_some k s l _ h with h1 | ⟨v, hv, e⟩
    · cases x with
      | atom n => exact Or.inl h1
      | cell k' v' =>
        have h2 : Treap.get (Treap.put a k' (setOf v')) k = some s := h1
        rw [Treap.get_put] at h2
        by_cases e : k = k'
        · subst e
          rw [if_pos rfl] at h2
          cases h2
          exact Or.inr ⟨v', List.mem_cons_self, rfl⟩
        · rw [if_neg e] at h2
          exact Or.inl h2
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, e⟩

/-- A key that the start holds stays held. -/
theorem get_jugFold_keep (k : Noun) : ∀ (l : List Noun) (a : FinMap Noun (FinMap Noun Unit)) (s : FinMap Noun Unit),
    Treap.get a k = some s → ∃ s', Treap.get (l.foldl jugStep a) k = some s' ∧ (s' = s ∨ ∃ v, C k v ∈ l ∧ s' = setOf v)
  | [], a, s, h => ⟨s, h, Or.inl rfl⟩
  | x :: l, a, s, h => by
    rw [List.foldl_cons]
    cases x with
    | atom n =>
      obtain ⟨s', h1, h2⟩ := get_jugFold_keep k l a s h
      refine ⟨s', h1, ?_⟩
      rcases h2 with h2 | ⟨v, hv, e⟩
      · exact Or.inl h2
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, e⟩
    | cell k' v' =>
      by_cases e : k = k'
      · subst e
        have h0 : Treap.get (Treap.put a k (setOf v')) k = some (setOf v') := by rw [Treap.get_put, if_pos rfl]
        obtain ⟨s', h1, h2⟩ := get_jugFold_keep k l _ _ h0
        refine ⟨s', h1, Or.inr ?_⟩
        rcases h2 with h2 | ⟨v, hv, e⟩
        · exact ⟨v', List.mem_cons_self, h2⟩
        · exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
      · have h0 : Treap.get (Treap.put a k' (setOf v')) k = some s := by rw [Treap.get_put, if_neg e]; exact h
        obtain ⟨s', h1, h2⟩ := get_jugFold_keep k l _ _ h0
        refine ⟨s', h1, ?_⟩
        rcases h2 with h2 | ⟨v, hv, e⟩
        · exact Or.inl h2
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, e⟩

/-- A key of a node is held, with the set of a node of that key. -/
theorem get_jugFold_mem (k : Noun) : ∀ (l : List Noun) (a : FinMap Noun (FinMap Noun Unit)) (v : Noun), C k v ∈ l →
    ∃ v', C k v' ∈ l ∧ Treap.get (l.foldl jugStep a) k = some (setOf v')
  | [], a, v, h => by cases h
  | x :: l, a, v, h => by
    rw [List.foldl_cons]
    by_cases hl : ∃ w, C k w ∈ l
    · obtain ⟨w, hw⟩ := hl
      obtain ⟨v', h1, h2⟩ := get_jugFold_mem k l (jugStep a x) w hw
      exact ⟨v', List.mem_cons_of_mem _ h1, h2⟩
    · have hx : x = C k v := by
        rcases List.mem_cons.mp h with e | h
        · exact e.symm
        · exact absurd ⟨v, h⟩ hl
      subst hx
      have h0 : Treap.get (jugStep a (C k v)) k = some (setOf v) := by
        show Treap.get (Treap.put a k (setOf v)) k = _
        rw [Treap.get_put, if_pos rfl]
      obtain ⟨s', h1, h2⟩ := get_jugFold_keep k l _ _ h0
      rcases h2 with h2 | ⟨w, hw, -⟩
      · subst h2
        exact ⟨v, List.mem_cons_self, h1⟩
      · exact absurd ⟨w, hw⟩ hl

/-- **THE ROUND TRIP**: a jug read off its noun by `jugOf` and written back by `jugNoun` is the noun. -/
theorem jugNoun_jugOf {n : Noun} (h : JugOK n) : jugNoun (jugOf n) = n := by
  refine isMap_ext (FinMap.isMap_toNoun _ _) h.1 fun kn vn => ?_
  show Get ((jugOf n).toNoun FinMap.setNoun) kn vn ↔ _
  rw [FinMap.get_toNoun]
  constructor
  · rintro ⟨k, s, hk, e1, rfl⟩
    have e1' : kn = k := e1
    subst e1'
    have hk' : Treap.get ((nodes n).foldl jugStep Treap.empty) kn = some s := hk
    rcases get_jugFold_some kn s _ _ hk' with h0 | ⟨v, hv, rfl⟩
    · rw [Treap.get_empty] at h0
      cases h0
    · obtain ⟨k', v', e, hg⟩ := mem_nodes_get h.1 hv
      cases e
      rw [setNoun_setOf (h.2 kn v hg)]
      exact hg
  · intro hg
    obtain ⟨v', hv', hget⟩ := get_jugFold_mem kn (nodes n) Treap.empty vn (get_mem_nodes hg)
    obtain ⟨k'', v'', e, hg'⟩ := mem_nodes_get h.1 hv'
    cases e
    have e2 : vn = v' := Get.unique h.1 hg hg'
    subst e2
    exact ⟨kn, setOf vn, hget, rfl, (setNoun_setOf (h.2 kn vn hg)).symm⟩

end Fast
end Link
end Formalization

#print axioms Formalization.Link.Fast.readMap_toNoun
#print axioms Formalization.Link.Fast.readSet_setNoun
#print axioms Formalization.Link.Fast.exists_jug
#print axioms Formalization.Link.Fast.exists_jugSock
#print axioms Formalization.Link.Fast.jugNoun_jugOf
