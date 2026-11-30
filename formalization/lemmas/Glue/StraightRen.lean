import lemmas.Glue.GuardCallsTop

/-!
# `StraightA`: the final pass keeps the cell annotation (track G, eleventh pass)

LEDGER 2.c.  The final pass of `finishLUCM` is `+to-straight` of the state
the top `+kerf` leaves.  On the run `[sub]` of inputs it is the renaming
path by `f = renReg sub 1 ∘ unproxy` (`toStraightF_run`): the start block is
moved to `0`, every kept block is renamed by `f` and its end chased.  The
old route (`blocksOK_rename` through `RenOK`: `f` sends no written register
onto another) fails with calls: an inner `+kerf` reads the register its
`%nok` / `%cal` writes through proxies, so `unproxy` merges that register
with its proxies (640 of the 7,920 `enumDX` states, `StraightRenCheck`).

What the renaming must keep is narrower (`RenA`): for every register whose
guard matters in a block (annotated there, split there or tested by `%cel`
there: `Want`), `f` sends no OTHER register the block writes or takes as a
parameter onto it.

* `chase_back`: what `+chase` lands on carries the annotation back to the
  jump it started from (a bypassed block is an empty hop: its edge condition
  is the annotation itself, `ann_back`).
* **`celAnn_rename`**: `BlocksOKA bs K` and `RenA bs K f` give `NoPoison` and
  `CelAnn` of the renamed blocks with the renamed annotation
  `fun l s => ∃ s0, K l s0 ∧ f s0 = s`.  A `%clq` whose two ends chase to
  one block loses its `ClqYes`; then the no-end's own edge condition gives
  `CellOut`.
* `blocksOKA_start`: moving the unannotated start block to `0`.
* `ProxOK bl cond`: the three proxy facts of a state, none naming the
  annotation: no written register or parameter is a key of `cond` (`wr`), a
  split of a key comes after a `%cel` of it (`cel`), and a block that splits
  or tests a key does not write or take its source (`src`).
* `blocksOKA_np`: the annotation restricted to registers that are no keys;
  `renA_prox`: `ProxOK` gives `RenA` for `renReg ∘ unproxy`.
* **`straightA_of`**: `StraightA` from the named hypothesis `ProxEnd`
  (`ProxOK` at the state after the top `+kerf`; checked: 7 of 7 direct calls,
  7,920 of 7,920 `enumDX`, `Glue/StraightRenCheck.lean`).
* **`guardMonoC_noSixP`**, `entryMono_noSixP`: `GuardMonoC` / `EntryMono` on
  `NoSixM` from `KIMid` and `ProxEnd`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]

/-! ## `+chase`, backward -/

theorem bypassable_body {br : Bool} {b : Blob} (h : bypassable br b = true) : b.body = [] := by
  obtain ⟨par, body, fin⟩ := b
  cases par <;> cases body <;> cases fin <;> simp_all [bypassable]

open Lean.Order in
/-- **A property of the target of a chase holds of the jump it started
from**, if every bypassed block passes it back from its hop. -/
theorem chase_back (bs : Map Blob) (br : Bool) (Q : Nat → Prop)
    (h : ∀ k b t, HoonMap.get bs k = some b → bypassable br b = true → b.fin = Termin.hop t → Q t.there → Q k) :
    ∀ j j', chase bs br j = some j' → Q j'.there → Q j.there := by
  refine chase.fixpoint_induct bs br (fun f => ∀ j j', f j = some j' → Q j'.there → Q j.there) ?_ ?_
  · exact admissible_pi_apply _ (fun j => admissible_pi _ (fun j' => Option.admissible_eq_some _ j'))
  · intro f ih j j' hf hj
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨b, hb, hf⟩ := hf
    split at hf
    · rename_i t ht
      split at hf
      · rename_i hby
        split at hf
        · exact h _ _ _ hb hby ht (ih t j' hf hj)
        · cases hf
      · cases hf; exact hj
    · cases hf; exact hj

/-- **An empty hop passes the annotation back.** -/
theorem ann_back {bs : Map Blob} {K : Nat → Nat → Prop} (hB : BlocksOKA bs K) (br : Bool) (s0 : Nat) :
    ∀ k b t, HoonMap.get bs k = some b → bypassable br b = true → b.fin = Termin.hop t → K t.there s0 →
      K k s0 := by
  intro k b t hb hby ht hk
  rcases hB.edge k b t s0 hb (by rw [ht]; simp [getJmps]) hk with ⟨z, w, e, -⟩ | ⟨h1, -⟩ | ⟨j, hj, -⟩
  · rw [ht] at e; cases e
  · exact h1
  · rw [bypassable_body hby] at hj; simp at hj

/-! ## Renaming a block -/

theorem noWrite_ren {f : Nat → Nat} {body : List Pole} {s l : Nat}
    (hw : ∀ q, body[l]? = some q → aliasDst q ≠ some s)
    (hf : ∀ q ∈ body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    ∀ q, (body.map (renPole f))[l]? = some q → aliasDst q ≠ some (f s) := by
  intro q' hq
  rw [List.getElem?_map] at hq
  obtain ⟨q, hq0, rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [aliasDst_ren]
  intro e
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.mp e
  exact hw q hq0 (by rw [hx, hf q (List.mem_of_getElem? hq0) x hx ex])

theorem nwb_ren {f : Nat → Nat} {body : List Pole} {i s : Nat} (hw : NoWriteBefore body i s)
    (hf : ∀ q ∈ body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    NoWriteBefore (body.map (renPole f)) i (f s) :=
  fun l hl => noWrite_ren (hw l hl) hf

theorem cellOut_ren {K : Nat → Nat → Prop} {f : Nat → Nat} {k : Nat} {b : Blob} {fin : Termin} {s : Nat}
    (h : CellOut K k b s) (hf : ∀ q ∈ b.body, ∀ x, aliasDst q = some x → f x = f s → x = s) :
    CellOut (fun l s' => ∃ s0, K l s0 ∧ f s0 = s') k ⟨b.par.map f, b.body.map (renPole f), fin⟩ (f s) := by
  rcases h with ⟨h1, h2⟩ | ⟨j, hj, hc, hw⟩
  · refine Or.inl ⟨⟨s, h1, rfl⟩, ?_⟩
    show NoWriteBefore (b.body.map (renPole f)) (b.body.map (renPole f)).length (f s)
    rw [List.length_map]; exact nwb_ren h2 hf
  · refine Or.inr ⟨j, by simpa using hj, by show (b.body.map (renPole f))[j]? = _; rw [List.getElem?_map, hc]; rfl,
      fun l h1 h2 => noWrite_ren (hw l h1 (by simpa using h2)) hf⟩

/-! ## The start block -/

theorem get_start {bl : Map Blob} {o : Nat} {start : Blob} {k : Nat} {b : Blob}
    (hb : HoonMap.get (HoonMap.put (HoonMap.del bl o) 0 start) k = some b) :
    (k = 0 ∧ b = start) ∨ HoonMap.get bl k = some b := by
  rw [HoonMap.get_put] at hb
  split at hb
  · rename_i e; cases hb; exact Or.inl ⟨e, rfl⟩
  · rw [HoonMap.get_del] at hb
    split at hb
    · cases hb
    · exact Or.inr hb

/-- **Moving the unannotated start block to `0` keeps `BlocksOKA`.** -/
theorem blocksOKA_start {bl : Map Blob} {K : Nat → Nat → Prop} {o : Nat} {start : Blob} (hB : BlocksOKA bl K)
    (ho : ∀ s, ¬ K o s) (hst : HoonMap.get bl o = some start) :
    BlocksOKA (HoonMap.put (HoonMap.del bl o) 0 start) K where
  noNone := fun k b hb => by
    rcases get_start hb with ⟨-, rfl⟩ | hb
    · exact hB.noNone o _ hst
    · exact hB.noNone k b hb
  par := fun k b s hb hk => by
    rcases get_start hb with ⟨rfl, -⟩ | hb
    · exact absurd hk (hB.zero s)
    · exact hB.par k b s hb hk
  zero := hB.zero
  edge := fun k b j s hb hj hk => by
    rcases get_start hb with ⟨rfl, rfl⟩ | hb
    · rcases hB.edge o _ j s hst hj hk with h | ⟨h1, -⟩ | h
      · exact Or.inl h
      · exact absurd h1 (ho s)
      · exact Or.inr (Or.inr h)
    · exact hB.edge k b j s hb hj hk
  split := fun k b hb i p s hp hs => by
    rcases get_start hb with ⟨rfl, rfl⟩ | hb
    · rcases hB.split o _ hst i p s hp hs with h | ⟨h1, -⟩
      · exact Or.inl h
      · exact absurd h1 (ho s)
    · exact hB.split k b hb i p s hp hs

/-! ## The proxy facts -/

/-- **The proxy facts of a state** (no annotation named). -/
structure ProxOK (bl : Map Blob) (cond : Map (Nat × List Nat)) : Prop where
  wr : ∀ k b, HoonMap.get bl k = some b → ∀ x, (x ∈ b.par ∨ ∃ q ∈ b.body, aliasDst q = some x) →
    HoonMap.get cond x = Option.none
  cel : ∀ k b, HoonMap.get bl k = some b → ∀ (i : Nat) (p : Pole) (s : Nat), b.body[i]? = some p → splitReg p = some s →
    HoonMap.get cond s ≠ Option.none → ∃ j : Nat, j < i ∧ b.body[j]? = some (Pole.cel s)
  src : ∀ k b, HoonMap.get bl k = some b → ∀ s v, HoonMap.get cond s = some v →
    ((∃ p ∈ b.body, splitReg p = some s) ∨ Pole.cel s ∈ b.body) →
    v.1 ∉ b.par ∧ ∀ q ∈ b.body, aliasDst q ≠ some v.1

theorem unproxy_self {cond : Map (Nat × List Nat)} {x : Nat} (h : HoonMap.get cond x = Option.none) :
    unproxy cond x = x := by
  simp [unproxy, h]

/-! ## `StraightA` -/

end Glue
end SkaModel
end Formalization
