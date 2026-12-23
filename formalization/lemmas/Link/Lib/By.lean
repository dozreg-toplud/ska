import lemmas.Link.Lib.In
import lemmas.Hoon.TapBy
import lemmas.Hoon.MapFolds
import lemmas.Compiler.TreapList

/-!
# Library links: the door `by` on the map of the compiler model (track LIB)

The arms of `by` that are no gates (`+tap`, `+key`, `+wyt`): the run meets the arm's formula on the door's
core, `C by.battery (C MAP ctx)`.  The map is the compiler model's `TreapMap mugF ν` under `HoonMap.toNoun f`.

* `+tap:by`: the pairs in the TAP order of the treap, `TreapMap.tap` (the function the model of `+soft-done`
  takes as `tapS`).
* `+key:by`: the set of the keys.  The class `HoonSet` has no noun law, so the result is at the pill's set of
  atoms (`CSet`, canonical: a set noun is fixed by its members), whatever order the keys are put in.
* `+wyt:by`: the number of keys.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp

/-- **`+tap:by`** on the map of the compiler model: `TreapMap.tap`. -/
theorem tapBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.battery (C (HoonMap.toNoun f m) ctx)) by.tap.arm
      = some (Tone.zero (listNoun (Tr.pairNoun f) (TreapMap.tap m))) := by
  have h := (tap_by (mug := mugF) ctx (TreapMap.toNoun f m) (m.2 f)).1
  rw [TreapMap.tapList_toNoun] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (nock_of_eval h)

/-- **`+wyt:by`** on the map of the compiler model: the number of its keys. -/
theorem wytBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.battery (C (HoonMap.toNoun f m) layer2)) by.wyt.arm
      = some (Tone.zero (A (HoonMapKeys.keys m).length)) := by
  have h := wyt_by layer2 (arith_layer1.1 : Below AddIn layer2) (TreapMap.toNoun f m) (Tree.of_isMap (m.2 f))
  rw [TreapMap.preorder_toNoun, List.length_map] at h
  have e : (HoonMapKeys.keys m).length = (TreapMap.rap m).length := List.length_map _
  rw [e]
  exact minkR_of_nock lib gul tr (nock_of_eval h)

/-- The members of the noun of a set (ported from the dead `lemmas/Compiler/CompSet.lean:114`). -/
theorem cs_has (m : CSet) (k : Noun) : Has (HoonSet.toNoun m) k ↔ ∃ x ∈ HoonSet.toList m, k = A x := by
  rw [cs_toNoun, FinMap.has_setNoun]
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨x, (cs_mem m x).2 h, rfl⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨x, (cs_mem m x).1 h, rfl⟩

/-- The members of a set that a list was put into. -/
theorem mem_foldl_put {S : Type} [HoonSet S] : ∀ (l : List Nat) (s : S) (y : Nat),
    y ∈ HoonSet.toList (l.foldl HoonSet.put s) ↔ y ∈ HoonSet.toList s ∨ y ∈ l
  | [], s, y => by simp
  | x :: l, s, y => by
    rw [List.foldl_cons, mem_foldl_put l _ y, HoonSet.mem_put, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-- The pill's set of atoms with the keys of a map of the compiler model. -/
noncomputable def keySetC {ν : Type} (m : TreapMap mugF ν) : CSet :=
  (HoonMapKeys.keys m).foldl HoonSet.put (HoonSet.empty : CSet)

theorem mem_keySetC {ν : Type} (m : TreapMap mugF ν) (y : Nat) :
    y ∈ HoonSet.toList (keySetC m) ↔ (HoonMap.get m y).isSome := by
  unfold keySetC
  rw [mem_foldl_put, HoonMapKeys.mem_keys]
  constructor
  · rintro (h | h)
    · exact absurd h (HoonSet.mem_empty y)
    · exact h
  · exact Or.inr

/-- **`+key:by`** on the map of the compiler model: the pill's set of atoms that has its keys. -/
theorem keyBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.battery (C (HoonMap.toNoun f m) layer2)) by.key.arm
      = some (Tone.zero (HoonSet.toNoun (keySetC m))) := by
  obtain ⟨out, he, hs, hh⟩ := key_by (mug := mugF) layer2 ⟨in.arm_at, gorIn_morIn_layer2⟩
    (TreapMap.toNoun f m) (m.2 f)
  have e : out = HoonSet.toNoun (keySetC m) := by
    apply isSet_ext hs (cs_isSet _)
    intro k
    rw [hh, cs_has]
    constructor
    · rintro ⟨v, hg⟩
      obtain ⟨x, w, rfl, hx, rfl⟩ := (Tr.Get_toNoun_iff f m.1 (m.2 f) _ _).1 hg
      refine ⟨x, (mem_keySetC m x).2 ?_, rfl⟩
      show (TreapMap.get m x).isSome = true
      unfold TreapMap.get
      rw [hx]
      rfl
    · rintro ⟨x, hx, rfl⟩
      have h1 : (TreapMap.get m x).isSome = true := (mem_keySetC m x).1 hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
      exact ⟨f v, (Tr.Get_toNoun_iff f m.1 (m.2 f) _ _).2 ⟨x, v, rfl, hv, rfl⟩⟩
  subst e
  exact minkR_of_nock lib gul tr (nock_of_eval he)

#print axioms tapBy_l2
#print axioms wytBy_l2
#print axioms keyBy_l2

end Link
end Formalization
