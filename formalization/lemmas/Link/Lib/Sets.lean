import lemmas.Link.Lib.By
import lemmas.Hoon.SetFolds
import lemmas.Hoon.GasBy
import lemmas.Compiler.TreapMap
import lemmas.KernelRfl

/-!
# Library links: `+silt`, `+wyt:in`, `+malt` (track LIB)

* `+silt` on a list of atoms: the pill's set of atoms (`CSet`) with the items put in order from the empty set,
  the model's `(l.foldl HoonSet.put HoonSet.empty)` (`Lazy.seen` of `lemmas/Run/Model/Ska/CompLazyArms.lean`).
* `+wyt:in` on the pill's set of atoms: the length of `HoonSet.toList`.
* `+malt` on a list of pairs with atom keys: the map of the compiler model with the pairs put in order from the
  empty map (`Lazy.index`).  `lemmas/Pill` has NO NAME for the formulas of `+malt` and `+molt`: the gate's
  battery is written out here (`maltBattery`), and `+molt` is read at its axis of the pill's core by the kernel
  (`molt_at`; the text of `moltArm` is ported from the dead `lemmas/Compiler/CompCopyLib.lean:30`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp

/-! ## `+silt` -/

/-- `+gas:in` of a list of atoms onto the noun of a set is the noun of the set with the items put in order. -/
theorem gasInF_cs : ∀ (l : List Nat) (s : CSet),
    gasInF mugF (HoonSet.toNoun s) (l.map A) = some (HoonSet.toNoun (l.foldl HoonSet.put s))
  | [], s => rfl
  | x :: rest, s => by
    have hp : putInF mugF (A x) (HoonSet.toNoun s) = some (HoonSet.toNoun (HoonSet.put s x)) :=
      FinMap.putInF_setNoun s x
    simp only [List.map_cons, gasInF, hp, List.foldl_cons]
    exact gasInF_cs rest _

theorem gas_in_gate (l : List Noun) (a out : Noun) (h : gasInF mugF a l = some out) :
    nock (C in.gas.battery (C (listN l) (C in.battery (C a layer2)))) in.gas.battery = some out := by
  nock_open in.gas.battery
  simp only [nock_exec, gas_in_loop layer2 gorIn_morIn_layer2 l a out h]

/-- `+silt` is `+gas:in` from the empty set. -/
theorem silt_gate (l : List Noun) (out : Noun) (h : gasInF mugF (A 0) l = some out) :
    nock (C silt.battery (C (listN l) layer2)) silt.battery = some out := by
  have hg := gas_in_gate l (A 0) out h
  nock_open silt.battery
  simp [nock_exec, in_arm, in.arm_at, in.gas.arm_at, gas_in_arm, hg]

/-- **`+silt`** on a list of atoms: the items put in order into the empty set. -/
theorem silt_l2 (lib : Lib) (l : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C silt.battery (C (listNoun A l) layer2)) silt.battery
      = some (Tone.zero (HoonSet.toNoun (l.foldl HoonSet.put (HoonSet.empty : CSet)))) := by
  have h := gasInF_cs l HoonSet.empty
  rw [HoonSet.toNoun_empty] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (silt_gate _ _ h)

/-! ## `+wyt:in` -/

/-- **`+wyt:in`** on the pill's set of atoms: the number of its members. -/
theorem wytIn_l2 (lib : Lib) (s : CSet) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.battery (C (HoonSet.toNoun s) layer2)) by.wyt.arm
      = some (Tone.zero (A (HoonSet.toList s).length)) := by
  have h := wyt_in layer2 (arith_layer1.1 : Below AddIn layer2) (HoonSet.toNoun s) (Tree.of_isSet (cs_isSet s))
  rw [cs_preorder, List.length_map] at h
  exact minkR_of_nock lib gul tr (nock_of_eval h)

/-! ## `+malt` -/

/-- The battery of the gate `+malt` of the pill's core: `(molt a)`. -/
def maltBattery : Noun :=
  C (A 8) (C (C (A 9) (C (A 766) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10)
    (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))

/-- `+molt` of the pill's core. -/
def moltArm : Noun :=
  (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 7)))) (C (A 9) (C (A 378) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))

theorem malt_at : slot? 382 layer2 = some (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) maltBattery) (C (A 0) (A 1))))) := by
  kernel_rfl

theorem molt_at : slot? 766 layer2 = some moltArm := by kernel_rfl

/-- `+gas:by` of pairs with atom keys onto the noun of a map is the noun of the map with the pairs put in
order. -/
theorem gasF_pairs {ν : Type} (f : ν → Noun) : ∀ (L : List (Nat × ν)) (m : TreapMap mugF ν),
    gasF mugF (HoonMap.toNoun f m) (L.map fun p => (A p.1, f p.2))
      = some (HoonMap.toNoun f (L.foldl (fun m p => HoonMap.put m p.1 p.2) m))
  | [], m => rfl
  | p :: rest, m => by
    simp only [List.map_cons, gasF, putF_hoonMap, List.foldl_cons]
    exact gasF_pairs f rest _

/-- **`+malt`** on a list of pairs with atom keys: the pairs put in order into the empty map. -/
theorem malt_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (L : List (Nat × ν)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C maltBattery (C (listNoun (Tr.pairNoun f) L) layer2)) maltBattery
      = some (Tone.zero (HoonMap.toNoun f
          (L.foldl (fun m p => HoonMap.put m p.1 p.2) (HoonMap.empty : TreapMap mugF ν)))) := by
  have h := gasF_pairs f L HoonMap.empty
  rw [HoonMap.toNoun_empty] at h
  have hg := gas_gate layer2 gorIn_morIn_layer2 _ (A 0) _ h
  have e : listNoun (Tr.pairNoun f) L = listN ((L.map fun p => (A p.1, f p.2)).map pairNoun) := by
    rw [listNoun_listN, List.map_map]
    rfl
  rw [e]
  generalize listN ((L.map fun p => (A p.1, f p.2)).map pairNoun) = xl at hg ⊢
  apply minkR_of_nock
  unfold maltBattery
  simp [nock_exec, molt_at, moltArm, by_arm, by.arm_at, gas_arm, by.gas.arm_at, hg]

#print axioms silt_l2
#print axioms wytIn_l2
#print axioms malt_l2

end Link
end Formalization
