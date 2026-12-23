import lemmas.Link.L2Base
import lemmas.Hoon.Layer2
import lemmas.Compiler.TreapMap

/-!
# The library callees of the generated links (track PIL)

An arm of the compiler calls arms of `hoon.hoon` (`+got:by`, `+put:by`, `+weld`, ..).  The links of those that
stand (`lemmas/Hoon`) are stated with `nock` on the Hoon model's own functions (`getF`, `putF`, `listN`).  A
generated layer two meets the call as `minkR` on the callee's battery, with the map in the form of the compiler
model (`HoonMap.toNoun f m` of the instance `TreapMap mugF`) and a list as `listNoun f l`.  This file moves each
standing link there, once per library arm.  `l2gen.py` names them in its table `STDLIB`.

The context of the library arm is the pill's own core (`Pill.layer2`): the caller's theorem carries the
hypothesis that its context has that core at the axis it reads (`hl2`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

theorem listNoun_listN {α : Type} (f : α → Noun) (l : List α) : listNoun f l = listN (l.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listNoun, listN, ih] at *

/-- **`+weld`** on two lists of the same encoder. -/
theorem weld_l2 (lib : Lib) {α : Type} (f : α → Noun) (l l' : List α) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (listNoun f l) (listNoun f l')) c)) weld.battery
      = some (Tone.zero (listNoun f (l ++ l'))) := by
  rw [listNoun_listN, listNoun_listN, listNoun_listN, List.map_append]
  exact minkR_of_nock lib gul tr (weld_gate_list c _ _)

/-- **`+got:by`** on the map of the compiler model, at a key that is there. -/
theorem gotBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν)
    (gul : Noun) (tr : Trace) (h : HoonMap.get m k = some v) :
    minkR lib gul tr (C by.got.battery (C (A k) (C by.battery (C (HoonMap.toNoun f m) layer2)))) by.got.battery
      = some (Tone.zero (f v)) := by
  have hg := getF_hoonMap f m k
  rw [h] at hg
  exact minkR_of_nock lib gul tr
    (got_gate layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ (A k) _ _ hg)

/-- **`+put:by`** on the map of the compiler model. -/
theorem putBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A k) (f v)) (C by.battery (C (HoonMap.toNoun f m) layer2))))
      by.put.battery = some (Tone.zero (HoonMap.toNoun f (HoonMap.put m k v))) :=
  minkR_of_nock lib gul tr (put_gate layer2 gorIn_morIn_layer2 (A k) (f v) _ _ (putF_hoonMap f m k v))

theorem listNoun_map {α β : Type} (f : β → Noun) (g : α → β) (l : List α) :
    listNoun f (l.map g) = listNoun (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listNoun, ih]

theorem listNoun_map_append {α β : Type} (f : β → Noun) (g : α → β) (l l' : List α) :
    listNoun f (l.map g ++ l'.map g) = listNoun (fun x => f (g x)) (l ++ l') := by
  rw [← List.map_append, listNoun_map]

/-- **`+turn` over an arbitrary gate** (one theorem for every caller; `+turn` is wet, the pill has one bell of
it per call site and all of them have this one formula).  The gate is `[bp bs bc]`; its own link is the
hypothesis `hf`: slammed on the encoding of an item `x` of the list, its Nock returns `F x`.  The product is
the list of the `F x`.  A caller gives `hf` from the link of its gate (the gate's layer one, or the run of a
small formula) and reads `F` off it.

LIMIT: `hf` is over `nock`, so this covers a gate that RETURNS on every item.  A gate that may crash, or that
reads the trace, needs the same theorem over `minkR`; a gate that threads the door's `gen` (`+roll`) needs the
state in `F`.  Neither is proved here: the first caller that needs one is to be reported, not worked around. -/
theorem turn_l2 (lib : Lib) {α : Type} (fa : α → Noun) (F : α → Noun) (l : List α) (bp bs bc gul : Noun)
    (tr : Trace) (hf : ∀ x ∈ l, nock (C bp (C (fa x) bc)) bp = some (F x)) :
    minkR lib gul tr (C turn.battery (C (C (listNoun fa l) (C bp (C bs bc))) layer2)) turn.battery
      = some (Tone.zero (listNoun F l)) := by
  have h := turn_gate layer2 homoIn_layer2 bp bs bc (fun y => (nock (C bp (C y bc)) bp).getD (A 0)) (l.map fa)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [hf x hx]; rfl)
  rw [listNoun_listN]
  have e : listNoun F l = listN ((l.map fa).map fun y => (nock (C bp (C y bc)) bp).getD (A 0)) := by
    rw [listNoun_listN, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [hf x hx]
  rw [e]
  exact minkR_of_nock lib gul tr h

#print axioms turn_l2
#print axioms weld_l2
#print axioms gotBy_l2
#print axioms putBy_l2

end Link
end Formalization
