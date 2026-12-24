import lemmas.Run.Model.Ska.RunShape
import lemmas.Link.Mold.Lazy
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Link.Lib.Sets

/-!
# The two equations of `+laze-copy` (helper k7)

`+laze-copy` (Hoon line 4823) builds `index` by `(malt (turn ents.second |=(e=laze-ent [o.e e])))` and reads it
with `(~(get by index) o.e)`; it builds `seen` by `(silt (turn ents.first |=(e=laze-ent o.e)))` and reads it with
`(~(has in seen) o.e)`.  The model `lazeCopy` (lemmas/Run/Model/Ska/RunShape.lean) states the two reads on the
lists: `lastE second.ents o` and `first.ents.any (·.o == o)`.  The links `malt_l2` and `silt_l2`
(lemmas/Link/Lib/Sets.lean) give the map and the set as folds of `put` from the empty one; the equations below
take those folds to the model's forms.  No premise: a key that is in the list twice is no exception.

`+gas:by` (and so `+malt`) puts the pairs from left to right, and `+put:by` at a key that is there replaces its
value: a later pair overwrites an earlier one, so `get` finds the LAST pair of the key, which is `lastE`
(`getLast?` of the entries with the key).  The two `example`s check this at a key put twice.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

section
variable {M : Type → Type} [HoonMap M]

/-- `get` on a map with a list of pairs put from left to right: the last pair of the key, or else the map's own
value. -/
theorem lazeCopy_get_foldl_put {α : Type} (key : α → Nat) (o : Nat) :
    ∀ (l : List α) (m : M α),
      HoonMap.get ((l.map fun e => (key e, e)).foldl (fun m p => HoonMap.put m p.1 p.2) m) o
        = ((l.filter fun e => key e == o).getLast?).or (HoonMap.get m o)
  | [], m => by simp
  | a :: rest, m => by
    rw [List.map_cons, List.foldl_cons, lazeCopy_get_foldl_put key o rest, HoonMap.get_put]
    by_cases h : key a = o
    · subst h
      cases hl : (rest.filter fun e => key e == key a).getLast? <;> simp [List.filter_cons, List.getLast?_cons, hl]
    · have h' : o ≠ key a := Ne.symm h
      simp [List.filter_cons, h, h']

/-- **`(~(get by (malt (turn sec |=(e [o.e e])))) o)` is `lastE sec o`.** -/
theorem malt_get_lastE {S : Type} [HoonSet S] (sec : List (LazeEnt S)) (o : Nat) :
    HoonMap.get ((sec.map fun e => (e.o, e)).foldl (fun m p => HoonMap.put m p.1 p.2)
      (HoonMap.empty : M (LazeEnt S))) o = lastE sec o := by
  rw [lazeCopy_get_foldl_put (fun e : LazeEnt S => e.o) o sec, HoonMap.get_empty, Option.or_none]
  rfl

/-- The check by hand at a key put twice: the map keeps the second value. -/
example {α : Type} (u v : α) :
    HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.empty : M α) 5 u) 5 v) 5 = some v := by
  simp [HoonMap.get_put]

end

/-- The check by hand at a key in the list twice: `lastE` takes the second entry. -/
example {S : Type} [HoonSet S] (e1 e2 : LazeEnt S) (h1 : e1.o = 5) (h2 : e2.o = 5) :
    lastE [e1, e2] 5 = some e2 := by
  simp [lastE, h1, h2]

/-- A key is in a set with a list of keys put iff it is in the list or in the set. -/
theorem lazeCopy_mem_foldl_put {S : Type} [HoonSet S] (k : Nat) :
    ∀ (l : List Nat) (s : S), k ∈ HoonSet.toList (l.foldl HoonSet.put s) ↔ k ∈ l ∨ k ∈ HoonSet.toList s
  | [], s => by simp
  | x :: r, s => by
    rw [List.foldl_cons, lazeCopy_mem_foldl_put k r, HoonSet.mem_put, List.mem_cons]
    rw [or_assoc]; exact or_left_comm

/-- **`(~(has in (silt (turn l key))) k)` is `l.any (key · == k)`.** -/
theorem silt_has_any {α S : Type} [HoonSet S] (key : α → Nat) (l : List α) (k : Nat) :
    decide (k ∈ HoonSet.toList ((l.map key).foldl HoonSet.put (HoonSet.empty : S)))
      = l.any (fun x => key x == k) := by
  have h := lazeCopy_mem_foldl_put (S := S) k (l.map key) HoonSet.empty
  have he : k ∉ HoonSet.toList (HoonSet.empty : S) := HoonSet.mem_empty k
  rw [Bool.eq_iff_iff, decide_eq_true_iff, h, List.any_eq_true, List.mem_map]
  simp [he]

/-- `index` of `+laze-copy`: `(malt (turn sec |=(e=laze-ent [o.e e])))` as the map of the compiler model (the
mold `k7-ent-index` of `molds-k7.txt` holds the list `sec` and encodes it by this map). -/
noncomputable def entIndex {S : Type} [HoonSet S] (sec : List (LazeEnt S)) : Compiler.TreapMap Hoon.mugF (LazeEnt S) :=
  (sec.map fun e => (e.o, e)).foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty

theorem entIndex_eq {S : Type} [HoonSet S] (sec : List (LazeEnt S)) :
    (sec.map fun e => (e.o, e)).foldl (fun m p => HoonMap.put m p.1 p.2) (HoonMap.empty : Compiler.TreapMap Hoon.mugF (LazeEnt S))
      = entIndex sec := rfl

/-- **`+malt` on the pairs `[o.e e]` of `+laze-copy`** (helper k11): `malt_l2` at the encoder of the pairs as the
run has it, opened (`Tr.pairNoun` unfolded by the mold `k7-ent-pair`), with the product read as `entIndex`. -/
theorem maltEntIndex_l2 {S : Type} [HoonSet S] (lib : Lib) (sec : List (LazeEnt S)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.malt.battery (C (listNoun (fun y : Nat × LazeEnt S => C (A y.fst) (lazeEntNoun y.snd))
        (sec.map fun p => (p.o, p))) Pill.layer2)) Pill.malt.battery
      = some (Tone.zero (HoonMap.toNoun lazeEntNoun (entIndex sec))) :=
  malt_l2 lib lazeEntNoun _ gul tr

/-- **`(~(get by index) o)` of `+laze-copy` is `lastE`.** -/
theorem entIndex_get {S : Type} [HoonSet S] (sec : List (LazeEnt S)) (o : Nat) :
    HoonMap.get (entIndex sec) o = lastE sec o :=
  malt_get_lastE sec o

/-- The test of the gate of the `skip` of `+laze-copy` (Hoon 4850, `/^3/$`): an entry of the second whose
identifier is in `seen` (the identifiers of `first`) and is not a soft call's.  `seen` is held as the list of the
first's entries (mold `k7-ent-seen`); `has:in` on its `silt` is `any` (`silt_has_any`). -/
def lazeSkipEnt {S : Type} [HoonSet S] (sofs : S) (seen : List (LazeEnt S)) (e : LazeEnt S) : Bool :=
  (seen.any fun x => x.o == e.o) && !sofsHas sofs e.o

/-- `sofsHas` (the model's `(~(has in sofs.gen) o)`) in the form `+has:in`'s link gives. -/
theorem sofsHas_decide {S : Type} [HoonSet S] (s : S) (o : Nat) : sofsHas s o = decide (o ∈ HoonSet.toList s) := by
  unfold sofsHas; exact List.contains_eq_mem o (HoonSet.toList s)

/-- The test `=(way.e way.u.m)` of `+laze-copy`: the nouns of two ways are equal iff the ways are. -/
theorem wayNoun_eq_iff : ∀ (w1 w2 : LazeWay), (listNoun wayStepNoun w1 = listNoun wayStepNoun w2) = (w1 = w2)
  | [], [] => by simp [listNoun]
  | [], _ :: _ => by simp [listNoun]
  | _ :: _, [] => by simp [listNoun]
  | (f1, y1) :: r1, (f2, y2) :: r2 => by
    simp only [listNoun, wayStepNoun_mk, Noun.cell.injEq, Noun.atom.injEq, wayNoun_eq_iff r1 r2, List.cons.injEq,
      Prod.mk.injEq]
    cases y1 <;> cases y2 <;> simp [flag]

#print axioms lazeCopy_get_foldl_put
#print axioms malt_get_lastE
#print axioms lazeCopy_mem_foldl_put
#print axioms silt_has_any
#print axioms entIndex_get
#print axioms maltEntIndex_l2
#print axioms sofsHas_decide
#print axioms wayNoun_eq_iff

end Link
end Formalization
