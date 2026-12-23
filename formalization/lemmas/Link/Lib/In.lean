import lemmas.Link.Lib.Lists
import lemmas.Link.Lib.Arith
import lemmas.Hoon.TapIn
import lemmas.Link.Lib.CSet
import lemmas.RunS.Looks

/-!
# Library links: the door `in` at the pill's set of atoms, and `+looks` (track LIB)

The class `HoonSet` has no law tying `toNoun` to `toList`, so a link of an arm of `in` is per instance: here the
canonical set of atoms `CSet` with `csHoonSet` (`lemmas/Link/Lib/CSet.lean`, the port of the instance of
`lemmas/Compiler/CompSet.lean`, a file that does not build at this head), `HoonSet.toNoun s = s.setNoun`.

`+tap:in` and `+tap:by` are ONE formula of the pill (`Pill.by.tap.arm`): the arm is not a gate, the run meets
its formula on the door's core, `C in.battery (C SET ctx)`.  The list of `~(tap in s)` is in the TAP order of
the treap (`FinMap.tap`), which the class does not have: `HoonSet.toList` is the order of `~(rep in s)`.
`looks_tap` closes the gap at the one reader of that list in the compiler, `+looks`: the sort by `gth` of the
tap is `looks s`, the model's function.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp

/-- The noun list of `~(tap in s)` on the noun of a set of atoms: the keys of `FinMap.tap`. -/
theorem cs_tapList (s : CSet) : tapList (HoonSet.toNoun s) = (s.tap.map Prod.fst).map A := by
  apply map_cell_inj (A 0)
  rw [cs_toNoun, ← tapList_toMap, FinMap.toMap_setNoun, FinMap.tapList_toNoun]
  simp only [List.map_map]
  rfl

/-- **`+tap:in`** at the pill's set of atoms: the keys in the tap order of the treap. -/
theorem tapIn_l2 (lib : Lib) (s : CSet) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.battery (C (HoonSet.toNoun s) ctx)) by.tap.arm
      = some (Tone.zero (listNoun A (s.tap.map Prod.fst))) := by
  have h := (tap_in (mug := mugF) ctx _ (cs_isSet s)).1
  rw [cs_tapList] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (nock_of_eval h)

/-- The tap of a set has its members, as the list of the class has. -/
theorem mem_cs_tap (s : CSet) (x : Nat) : x ∈ s.tap.map Prod.fst ↔ x ∈ HoonSet.toList s := by
  rw [cs_mem, List.mem_map]
  constructor
  · rintro ⟨⟨k, u⟩, h, rfl⟩
    exact (FinMap.mem_tap s k u).1 h
  · intro h
    exact ⟨(x, ()), (FinMap.mem_tap s x ()).2 h, rfl⟩

/-- The tap of a set has no key twice. -/
theorem cs_tap_nodup (s : CSet) : (s.tap.map Prod.fst).Nodup := by
  have hp := tapList_pairwise (FinMap.isMap_toNoun (fun _ => A 0) s)
  rw [FinMap.tapList_toNoun, List.pairwise_map] at hp
  unfold List.Nodup
  rw [List.pairwise_map]
  refine hp.imp ?_
  rintro a b ⟨kx, vx, ky, vy, e1, e2, ne, _⟩ hab
  simp only [Noun.cell.injEq] at e1 e2
  apply ne
  rw [← e1.1, ← e2.1, hab]

/-- The quicksort by `gth` of a list without repeats falls strictly. -/
theorem qsortT_gth_desc : ∀ (n : Nat) (L : List Nat), L.length ≤ n → L.Nodup →
    Desc (qsortT (fun a b => decide (b < a)) L) := by
  intro n
  induction n with
  | zero =>
    intro L hn _
    have : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    subst this
    simp [qsortT, Desc]
  | succ n ih =>
    intro L hn hd
    cases L with
    | nil => simp [qsortT, Desc]
    | cons x xs =>
      have hl : xs.length ≤ n := by simpa using hn
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
      have l1 := Nat.le_trans (List.length_filter_le (fun c => decide (x < c)) xs) hl
      have l2 := Nat.le_trans (List.length_filter_le (fun c => !decide (x < c)) xs) hl
      have d1 := ih _ l1 (hxs.filter _)
      have d2 := ih _ l2 (hxs.filter _)
      unfold Desc at d1 d2 ⊢
      rw [qsortT, List.pairwise_append, List.pairwise_cons]
      refine ⟨d1, ⟨?_, d2⟩, ?_⟩
      · intro b hb
        rw [mem_qsortT _ _ _ l2, List.mem_filter] at hb
        have hne : b ≠ x := fun e => hx (e ▸ hb.1)
        have : ¬ x < b := by simpa using hb.2
        omega
      · intro a ha b hb
        rw [mem_qsortT _ _ _ l1, List.mem_filter] at ha
        have hxa : x < a := by simpa using ha.2
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hxa
        · rw [mem_qsortT _ _ _ l2, List.mem_filter] at hb
          have : ¬ x < b := by simpa using hb.2
          omega

/-- **`+looks` is the sort by `gth` of the tap**: the list that `(sort ~(tap in lok) gth)` makes of the pill's
set is the model's `looks lok` (the one list that falls and has the members of the set). -/
theorem looks_tap (s : CSet) : qsortT (fun a b => decide (b < a)) (s.tap.map Prod.fst) = looks s :=
  (looks_eq_of_mem (qsortT_gth_desc _ _ (Nat.le_refl _) (cs_tap_nodup s))
    (fun y => by rw [mem_qsortT _ _ _ (Nat.le_refl _), mem_cs_tap])).symm

/-- **`+sort` by the gate `+gth`** on a list of atoms (the gate as `+looks` hands it: `[gth.battery _ layer1]`). -/
theorem sortGth_l2 (lib : Lib) (L : List Nat) (bs gul : Noun) (tr : Trace) :
    minkR lib gul tr (C sort.battery (C (C (listNoun A L) (C gth.battery (C bs layer1))) layer2)) sort.battery
      = some (Tone.zero (listNoun A (qsortT (fun a b => decide (b < a)) L))) :=
  sort_l2 lib A (fun a b => decide (b < a)) rfl (fun x _ y _ gul tr => gth_l2 lib x y gul tr) gul tr

#print axioms tapIn_l2
#print axioms looks_tap
#print axioms sortGth_l2

end Link
end Formalization
