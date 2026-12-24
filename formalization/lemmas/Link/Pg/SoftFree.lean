import lemmas.Link.ModelEq.TopoSet
import lemmas.Link.Lib.All
import lemmas.Link.Mold.Op
import lemmas.Link.StdLib

/-!
# `+soft-free` with its two sets (track PG, run four)

```hoon
++  soft-free
  |=  [o=@uwoo las=@uwoo def=(set @uvre)]
  ^-  ?
  =|  seen=(set @uwoo)
  =/  todo=(list @uwoo)  ~[o]
  |-  ^-  ?
  ?~  todo  &
  ?:  |(=(las i.todo) (~(has in seen) i.todo))  $(todo t.todo)
  =/  =blob  (~(got by blocks.gen) i.todo)
  ?:  (lien body.blob |=(op=pole (lien (get-regs op) ~(has in def))))  |
  ..
  $(todo (weld nex t.todo), seen (~(put in seen) i.todo))
```

The model `softFreeF` (`lemmas/Run/Model/Ska/SccLoopSoftTry.lean`) keeps `seen` and `def` as LISTS (`i :: seen`,
`i ∈ seen`, `· ∈ dfn`); the Nock run holds two treaps.  The twin `softFreeT` is on the set class of the model for
`seen` (`HoonSet S`: `put`, and membership in `toList`, which is what `has:in` answers) and on a set of the
driver for `def` (`FinMap Nat Unit`, `Treap.has`), with ONE theorem:

* `softFreeT_eq`: from a set and a list with the same members (`SawOf`, track L2M's relation of `+bb-topo`), and a
  `def` with the members of `dfn`, the walk on the sets IS the walk on the lists, fuel by fuel.

`softFreeHit` is the gate of the outer `+lien` (Hoon 5644), `softFreeArm` the arm at its entry (no `seen`, `~[o]`).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

variable {Map : Type → Type} [HoonMap Map] {S : Type} [HoonSet S]

/-- The gate of the outer `+lien` of `+soft-free`: the op reads a register of `def`. -/
noncomputable def softFreeHit (dfs : FinMap Nat Unit) (op : Pole) : Bool := (Opt.poleRegs op).any fun r => Treap.has dfs r

/-- The loop of `+soft-free` (Hoon 5640) on the sets of the Hoon, with the fuel of the model. -/
noncomputable def softFreeT (blocks : Map Blob) (las : Nat) (dfs : FinMap Nat Unit) : Nat → List Nat → S → Option Bool
  | 0, _, _ => none
  | _ + 1, [], _ => some true
  | n + 1, i :: todo, seen =>
    if i = las ∨ i ∈ HoonSet.toList seen then softFreeT blocks las dfs n todo seen else
    match HoonMap.get blocks i with
    | none => none
    | some b =>
      if b.body.any (softFreeHit dfs) then some false else
      if finNext b.fin = [] then some false else
      softFreeT blocks las dfs n (finNext b.fin ++ todo) (HoonSet.put seen i)

/-- **The walk on the sets is the walk on the lists.** -/
theorem softFreeT_eq (blocks : Map Blob) (las : Nat) (dfs : FinMap Nat Unit) (dfn : List Nat)
    (hd : ∀ x, Treap.has dfs x = true ↔ x ∈ dfn) :
    ∀ (n : Nat) (todo : List Nat) (seen : S) (l : List Nat), SawOf seen l →
      softFreeT blocks las dfs n todo seen = softFreeF blocks las dfn n todo l
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, i :: todo, seen, l, h => by
    have hb : ∀ b : Blob, b.body.any (softFreeHit dfs) = b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) := by
      intro b
      congr 1
      funext op
      unfold softFreeHit
      congr 1
      funext r
      rw [Bool.eq_iff_iff, hd r, decide_eq_true_iff]
    unfold softFreeT softFreeF
    by_cases hi : i = las ∨ i ∈ l
    · have hi' : i = las ∨ i ∈ HoonSet.toList seen := hi.imp id (h i).2
      rw [if_pos hi, if_pos hi']
      exact softFreeT_eq blocks las dfs dfn hd n todo seen l h
    · have hi' : ¬ (i = las ∨ i ∈ HoonSet.toList seen) := fun c => hi (c.imp id (h i).1)
      rw [if_neg hi, if_neg hi']
      cases HoonMap.get blocks i with
      | none => rfl
      | some b =>
        dsimp only
        rw [hb b]
        split
        · rfl
        · split
          · rfl
          · exact softFreeT_eq blocks las dfs dfn hd n _ _ _ (h.put i)

/-- A `def` made by `+silt` has the members of its list. -/
theorem softFree_silt (dfn : List Nat) (x : Nat) : Treap.has (Treap.silt dfn : FinMap Nat Unit) x = true ↔ x ∈ dfn :=
  Treap.has_silt dfn x

/-- `(weld nex t.todo)` with `nex` written out (`~[there.t.fin.blob]`): the list of one successor. -/
theorem weld_one_l2 (lib : Lib) (a : Nat) (l : List Nat) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (C (A a) (A 0)) (listNoun A l)) c)) weld.battery
      = some (Tone.zero (C (A a) (listNoun A l))) :=
  weld_l2 lib A [a] l c gul tr

/-- The same with two successors (`~[there.z.fin.blob there.o.fin.blob]`). -/
theorem weld_two_l2 (lib : Lib) (a b : Nat) (l : List Nat) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (C (A a) (C (A b) (A 0))) (listNoun A l)) c)) weld.battery
      = some (Tone.zero (C (A a) (C (A b) (listNoun A l)))) :=
  weld_l2 lib A [a, b] l c gul tr

#print axioms softFreeT_eq
#print axioms weld_two_l2
#print axioms softFree_silt

end Link
end Formalization
