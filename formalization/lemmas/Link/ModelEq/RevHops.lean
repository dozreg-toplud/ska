import lemmas.Link.ModelEq.TopoSet
import lemmas.Ska.OptHops

/-!
# `+rev-cfg` and `+remove-hops` with their sets as sets (track L2M, run three)

The model (`lemmas/Ska/OptTopo.lean`, `lemmas/Ska/OptHops.lean`) keeps two sets of block labels as lists:

* `+rev-cfg` takes `topo-set=(set @uwoo)`, and both callers pass `(sy topo)`; the model `Opt.revCfg` takes
  the list `topo` and tests `o ∈ topo`.
* `+remove-hops` threads `saw=(set @uwoo)` through its `+roll` and answers `!=(~ saw.gen)`; the model
  `Opt.removeHops` threads a list and answers `saw ≠ []`.

So both need a twin on the pill's type before a link can be stated (the noun of a list is not the noun of a
set).  The twins here differ from the model in that one type only:

* `revCfgT bl ts`, with `revCfgT_of` (any set with the members of the list) and **`revCfgT_eq`** at the set
  the callers build, `topo.foldl HoonSet.put HoonSet.empty` (the value of the library link of `+silt`,
  `siltLS_l2` of `lemmas/Link/Lib/SetOps.lean`): no side condition.
* `revCfgC`: `revCfgT` with `+get-jmps` as the Nock answers at `%lti` (`getJmpsH` of `TopoSet.lean`), and
  `revCfgC_eq` under "no block ends in `%lti`" (`Opt.NoLti` written out), as for `+bb-topo`.
* `hopChainT`, `hopsStepT`, `removeHopsT S fuel bl rev topo`, with **`removeHopsT_eq`**: no side condition.

Nothing here is a link; the statements are about the model only.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt

variable {Map : Type → Type} [HoonMap Map] {S : Type} [HoonSet S]

/-- The members of a set built by `+put:in` from a list, over a set. -/
theorem mem_putSaw (l : List Nat) : ∀ (s : S) (x : Nat),
    x ∈ HoonSet.toList (l.foldl HoonSet.put s) ↔ x ∈ l ∨ x ∈ HoonSet.toList s := by
  induction l with
  | nil => intro s x; simp
  | cons a l ih =>
    intro s x
    rw [List.foldl_cons, ih, HoonSet.mem_put, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- The set of a list (`+silt`, `+sy`) has the members of the list. -/
theorem SawOf.silt (l : List Nat) : SawOf (l.foldl HoonSet.put (HoonSet.empty : S)) l := by
  intro x
  rw [mem_putSaw]
  have := HoonSet.mem_empty (S := S) x
  simp [this]

/-! ## `+rev-cfg` -/

/-- The gate of the `+rep:by` of `+rev-cfg`, with `topo-set` a set. -/
def revStepT (bl : Map Blob) (ts : S) (acc : Map (List Nat)) (o : Nat) : Map (List Nat) :=
  match HoonMap.get bl o with
  | some v =>
    if o ∈ HoonSet.toList ts then (getJmps v.fin).foldl (fun acc j => addJa acc j.there o) acc else acc
  | none => acc

/-- `+rev-cfg` with `topo-set` a set. -/
def revCfgT [MapKeys Map] (bl : Map Blob) (ts : S) : Map (List Nat) :=
  (MapKeys.keys bl).foldl (revStepT bl ts) HoonMap.empty

theorem revStepT_eq (bl : Map Blob) {ts : S} {topo : List Nat} (h : SawOf ts topo) :
    revStepT bl ts = revStep bl topo := by
  funext acc o
  unfold revStepT revStep
  cases HoonMap.get bl o with
  | none => rfl
  | some v =>
    by_cases hm : o ∈ topo
    · have hm' : o ∈ HoonSet.toList ts := (h o).2 hm
      simp [hm, hm']
    · have hm' : o ∉ HoonSet.toList ts := fun x => hm ((h o).1 x)
      simp [hm, hm']

/-- `+rev-cfg` on a set with the members of `topo` is the model. -/
theorem revCfgT_of [MapKeys Map] (bl : Map Blob) {ts : S} {topo : List Nat} (h : SawOf ts topo) :
    revCfgT bl ts = revCfg bl topo := by
  unfold revCfgT revCfg
  rw [revStepT_eq bl h]

/-- **`+rev-cfg` at the set its callers pass, `(sy topo)`, IS the model.** -/
theorem revCfgT_eq [MapKeys Map] (bl : Map Blob) (topo : List Nat) :
    revCfgT bl (topo.foldl HoonSet.put (HoonSet.empty : S)) = revCfg bl topo :=
  revCfgT_of bl (SawOf.silt topo)

/-- The gate of the `+rep:by` with `+get-jmps` as the Nock answers at `%lti`. -/
def revStepC (bl : Map Blob) (ts : S) (acc : Map (List Nat)) (o : Nat) : Map (List Nat) :=
  match HoonMap.get bl o with
  | some v =>
    if o ∈ HoonSet.toList ts then (getJmpsH v.fin).foldl (fun acc j => addJa acc j.there o) acc else acc
  | none => acc

/-- `+rev-cfg` in the shape of the Nock. -/
def revCfgC [MapKeys Map] (bl : Map Blob) (ts : S) : Map (List Nat) :=
  (MapKeys.keys bl).foldl (revStepC bl ts) HoonMap.empty

/-- With no block ending in `%lti` (the mold `termin` of the Hoon has no such case) the two agree. -/
theorem revCfgC_eq [MapKeys Map] (bl : Map Blob) (ts : S)
    (h : ∀ o b, HoonMap.get bl o = some b → ∀ n s z o', b.fin ≠ Termin.lti n s z o') :
    revCfgC bl ts = revCfgT bl ts := by
  have e : revStepC bl ts = revStepT bl ts := by
    funext acc o
    unfold revStepC revStepT
    cases hg : HoonMap.get bl o with
    | none => rfl
    | some v => simp only [getJmpsH_eq v.fin (h o v hg)]
  unfold revCfgC revCfgT
  rw [e]

/-! ## `+remove-hops` -/

/-- The chain of merges at one block, with `saw` a set. -/
def hopChainT (bl : Map Blob) (rev : Map (List Nat)) :
    Nat → Nat → Blob → List (List Pole) → S → Option (Blob × S)
  | 0, _, _, _, _ => none
  | n + 1, o, bnew, segs, saw =>
    match bnew.fin with
    | Termin.hop t =>
      let pre := getJa rev t.there
      if pre = [] then none
      else if pre ≠ [o] then some (hopDone bnew segs, saw)
      else (HoonMap.get bl t.there).bind fun b1 =>
        (hopSeg t.args b1.par b1.body).bind fun seg =>
          hopChainT bl rev n t.there { bnew with fin := b1.fin } (seg :: segs) (HoonSet.put saw t.there)
    | _ => some (hopDone bnew segs, saw)

/-- The gate of the `+roll` over `topo`, with `saw` a set. -/
def hopsStepT (fuel : Nat) (bl : Map Blob) (rev : Map (List Nat)) (acc : Map Blob × S) (o : Nat) :
    Option (Map Blob × S) :=
  if o ∈ HoonSet.toList acc.2 then some acc
  else (HoonMap.get bl o).bind fun b =>
    (hopChainT bl rev fuel o b [] acc.2).map fun r => (HoonMap.put acc.1 o r.1, r.2)

/-- `+remove-hops` with `saw` a set: `!=(~ saw.gen)` is "the set is not empty". -/
def removeHopsT (S : Type) [HoonSet S] (fuel : Nat) (bl : Map Blob) (rev : Map (List Nat)) (topo : List Nat) :
    Option (Bool × Map Blob) :=
  (topo.foldlM (hopsStepT (S := S) fuel bl rev) (HoonMap.empty, HoonSet.empty)).map
    fun r => (!HoonSet.isEmpty r.2, r.1)

/-- The same first part, and the same members seen. -/
def SawR {α : Type} (a : α × S) (b : α × List Nat) : Prop := a.1 = b.1 ∧ SawOf a.2 b.2

/-- **The chain on the set against the chain on the list.** -/
theorem hopChainT_rel (bl : Map Blob) (rev : Map (List Nat)) :
    ∀ (n o : Nat) (bnew : Blob) (segs : List (List Pole)) (s : S) (l : List Nat), SawOf s l →
      OptRel SawR (hopChainT bl rev n o bnew segs s) (hopChain bl rev n o bnew segs l)
  | 0, _, _, _, _, _, _ => by simp [hopChainT, hopChain, OptRel]
  | n + 1, o, bnew, segs, s, l, hs => by
      rw [hopChainT, hopChain]
      split
      · rename_i t ht
        simp only [ht]
        by_cases h1 : getJa rev t.there = []
        · simp only [if_pos h1]
          trivial
        · by_cases h2 : getJa rev t.there = [o]
          · have h2' : ¬ (getJa rev t.there ≠ [o]) := fun h => h h2
            simp only [if_neg h1, if_neg h2']
            cases HoonMap.get bl t.there with
            | none => trivial
            | some b1 =>
              simp only [Option.bind_some]
              cases hopSeg t.args b1.par b1.body with
              | none => trivial
              | some seg =>
                simp only [Option.bind_some]
                exact hopChainT_rel bl rev n t.there _ _ _ _ (hs.put t.there)
          · have h2' : getJa rev t.there ≠ [o] := h2
            simp only [if_neg h1, if_pos h2']
            exact ⟨rfl, hs⟩
      · rename_i hne
        split
        · rename_i t ht
          exact absurd ht (hne t)
        · exact ⟨rfl, hs⟩

theorem hopsStepT_rel (fuel : Nat) (bl : Map Blob) (rev : Map (List Nat))
    (a : Map Blob × S) (b : Map Blob × List Nat) (o : Nat) (r : SawR a b) :
    OptRel SawR (hopsStepT fuel bl rev a o) (hopsStep fuel bl rev b o) := by
  unfold hopsStepT hopsStep
  by_cases hm : o ∈ b.2
  · have hm' : o ∈ HoonSet.toList a.2 := (r.2 o).2 hm
    simpa [hm, hm', OptRel] using r
  · have hm' : o ∉ HoonSet.toList a.2 := fun x => hm ((r.2 o).1 x)
    simp only [hm, hm', if_false]
    cases HoonMap.get bl o with
    | none => simp [OptRel]
    | some blk =>
      simp only [Option.bind_some]
      have h := hopChainT_rel bl rev fuel o blk [] a.2 b.2 r.2
      revert h
      cases hopChainT bl rev fuel o blk [] a.2 <;> cases hopChain bl rev fuel o blk [] b.2 <;>
        simp [OptRel, SawR]
      intro h1 h2
      exact ⟨by rw [r.1, h1], h2⟩

/-- **`+remove-hops` on the set IS the model.** -/
theorem removeHopsT_eq (fuel : Nat) (bl : Map Blob) (rev : Map (List Nat)) (topo : List Nat) :
    removeHopsT S fuel bl rev topo = removeHops fuel bl rev topo := by
  have h := foldlM_rel (R := SawR (S := S) (α := Map Blob))
    (f := hopsStepT (S := S) fuel bl rev) (g := hopsStep fuel bl rev)
    (fun a b x r => hopsStepT_rel fuel bl rev a b x r) topo
    (HoonMap.empty, HoonSet.empty) (HoonMap.empty, []) ⟨rfl, SawOf.empty⟩
  unfold removeHopsT removeHops
  revert h
  cases topo.foldlM (hopsStepT (S := S) fuel bl rev) (HoonMap.empty, HoonSet.empty) <;>
    cases topo.foldlM (hopsStep fuel bl rev) (HoonMap.empty, []) <;> simp [OptRel, SawR]
  rename_i a b
  intro h1 h2
  refine ⟨?_, h1⟩
  by_cases hb : b.2 = []
  · have : HoonSet.toList a.2 = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx
      have := (h2 x).1 hx
      rw [hb] at this
      exact absurd this (List.not_mem_nil)
    simp [hb, (HoonSet.isEmpty_iff a.2).2 this]
  · have : ¬ HoonSet.isEmpty a.2 = true := by
      intro he
      have hl := (HoonSet.isEmpty_iff a.2).1 he
      apply hb
      apply List.eq_nil_iff_forall_not_mem.2
      intro x hx
      have := (h2 x).2 hx
      rw [hl] at this
      exact absurd this (List.not_mem_nil)
    simp [hb, this]

end Link
end Formalization

#print axioms Formalization.Link.revCfgT_eq
#print axioms Formalization.Link.revCfgC_eq
#print axioms Formalization.Link.removeHopsT_eq
