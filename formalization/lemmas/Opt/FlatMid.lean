import lemmas.Opt.StraightCarry
import lemmas.Total.BakeMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The flat poison certificate at the mid-states of the finish (track OPT, run one)

The totality track reads a state behind the walk through one view, `Total.midView g o giv pre` (`FinishMid.lean`):
block 0 fills the given registers and hops to the entry block `o`; a block of `g` has the ops `pre k` behind its
body, and proxies are read as their bases.  Its clauses for the steps of the finish live in `Total.MidN`.

* **`FlatMid g o giv pre`**: the view has a flat poison certificate over all its blocks,
  `∃ Z, PoisFlatV (midView g o giv pre) Z` (`StraightCarry.lean`).  One clause over the same view: a set `Z` of
  registers of the view that holds every parameter passed `~` or a register of `Z`, is closed under `%mov`, and is
  really read by no op and no end.  Since the view reads proxies as their bases, `Z` is a set of bases; since its
  block 0 hops to the entry without arguments and the entry block has no parameter (`MidN.ent`), nothing is asked
  of the label 0.
* **`flatMid_bake`**: the load of the baked registers (`addOps` of `%imm` ops at the entry block) keeps `FlatMid`,
  at any given registers (`PoisFlatV.of_blocks`).
* **`flatMid_straight`**: the step `+to-straight`.  Under `StraightPre g o` and `MidN g o (flattenNeed ned) ..` (the
  hypotheses of the totality track's `StraightN`), `FlatMid` of the state gives a poison certificate
  (`Glue.PoisAnn`) of the straight: the first half of `StaticAnn` (`EntryStatic.lean`).

Executed (rows `OPT flatMid`, 2026-12-23, on `midL` of the totality track's rows): see the report of the track.
NOT proved here: `FlatMid` of the state `+to-straight` takes.  It is made by `+soft-done` (the `~` at the join of a
deferred `%mean`; before it `Z` is empty by the clause `some` of `PreOptN`) and kept by the load of the baked
registers and by `+coerce-soft`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-- **The flat poison certificate of a mid-state**, over the totality track's view of it. -/
def FlatMid (g : Comp.Gen TM) (o : Nat) (giv : List Nat) (pre : Nat → List Pole) : Prop :=
  ∃ Z : Nat → Prop, PoisFlatV (midView g o giv pre) Z

/-- A block of the view with no ops behind, at a label that is not 0. -/
theorem midView_get {g : Comp.Gen TM} {o : Nat} {giv : List Nat} {k : Nat} (hk : k ≠ 0) :
    midView g o giv (fun _ => []) k = (HoonMap.get g.blocks k).map (renBlob (unproxy g.cond)) := by
  unfold midView
  rw [if_neg hk]
  cases HoonMap.get g.blocks k with
  | none => rfl
  | some b => simp [renBlob]

/-- **The flat certificate passes to a view with the same parameters and ends**, whose ops are ops of the old
block or ops that move nothing and really read nothing (an `%imm`). -/
theorem PoisFlatV.of_blocks {V V' : Nat → Option Blob} {Z : Nat → Prop} (h : PoisFlatV V Z)
    (hb : ∀ k b', V' k = some b' → ∃ b0, V k = some b0 ∧ b0.par = b'.par ∧ b0.fin = b'.fin ∧
      ∀ q ∈ b'.body, q ∈ b0.body ∨ (movSrc q = Option.none ∧ poleReads (A 1) q = [])) : PoisFlatV V' Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o b' j bt' a hb' hj hbt' ha hz
    obtain ⟨b0, h0, -, hfin, -⟩ := hb o b' hb'
    obtain ⟨bt0, ht0, hpar, -, -⟩ := hb j.there bt' hbt'
    exact h.pass o b0 j bt0 a h0 (by rw [hfin]; exact hj) ht0 (by rw [hpar]; exact ha) hz
  · intro o b' q s d hb' hq hs hd hz
    obtain ⟨b0, h0, -, -, hbody⟩ := hb o b' hb'
    rcases hbody q hq with hq0 | ⟨hm, -⟩
    · exact h.mov o b0 q s d h0 hq0 hs hd hz
    · rw [hm] at hs; cases hs
  · intro o b' p r hb' hp hr
    obtain ⟨b0, h0, -, -, hbody⟩ := hb o b' hb'
    rcases hbody p hp with hp0 | ⟨-, hrd⟩
    · exact h.body o b0 p r h0 hp0 hr
    · rw [hrd] at hr; cases hr
  · intro o b' r hb' hr
    obtain ⟨b0, h0, -, hfin, -⟩ := hb o b' hb'
    exact h.fin o b0 r h0 (by rw [hfin]; exact hr)

/-- **The load of the baked registers keeps `FlatMid`**, at any given registers (the given registers only name
the fills of block 0 of the view, which move nothing and read nothing). -/
theorem flatMid_bake {g3 g4 : Comp.Gen TM} {o : Nat} {giv giv' : List Nat} {b : Blob} {bk : List (Nat × Noun)}
    (hd : g3.drop = false) (hb : HoonMap.get g3.blocks o = some b)
    (hadd : addOps o (bk.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4))
    (hF : FlatMid g3 o giv (fun _ => [])) : FlatMid g4 o giv' (fun _ => []) := by
  obtain ⟨Z, hZ⟩ := hF
  obtain ⟨hget, hcond, -, -⟩ := addOps_live hd hb hadd
  refine ⟨Z, hZ.of_blocks fun k b' hk => ?_⟩
  by_cases k0 : k = 0
  · subst k0
    refine ⟨⟨[], fillOps giv, Termin.hop ⟨[], o⟩⟩, by simp [midView], ?_⟩
    have e : b' = ⟨[], fillOps giv', Termin.hop ⟨[], o⟩⟩ := by simpa [midView] using hk.symm
    subst e
    refine ⟨rfl, rfl, fun q hq => Or.inr ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, rfl⟩
  · rw [midView_get k0, hcond] at hk
    rw [midView_get k0]
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hk
    rw [hget] at hc'
    by_cases ko : k = o
    · rw [if_pos ko] at hc'
      cases hc'
      refine ⟨renBlob (unproxy g3.cond) b, by rw [ko, hb]; rfl, rfl, rfl, fun q hq => ?_⟩
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp (show q ∈ (List.map (fun (x : Nat × Noun) => Pole.imm x.2 x.1) bk ++
        b.body).map (renPole (unproxy g3.cond)) from hq)
      rcases List.mem_append.mp hq0 with hi | hbd
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hi
        exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (List.mem_map.mpr ⟨q0, hbd, rfl⟩)
    · rw [if_neg ko] at hc'
      exact ⟨renBlob (unproxy g3.cond) c', by rw [hc']; rfl, rfl, rfl, fun q hq => Or.inl hq⟩

/-- **`+to-straight` takes `FlatMid` to a poison certificate of the straight.** -/
theorem flatMid_straight {g : Comp.Gen TM} {o : Nat} {ned : Need} {str : Straight TM} (sp : StraightPre g o)
    (M : MidN g o (flattenNeed ned) (fun _ => [])) (hF : FlatMid g o (flattenNeed ned) (fun _ => []))
    (h : toStraightF g.cond g.blocks ned o = some str) : ∃ W, PoisAnn (HoonMap.get str.blocks) W := by
  obtain ⟨Z, hZ⟩ := hF
  obtain ⟨start, hs, hpar⟩ := M.ent
  have ho : o ≠ 0 := by
    intro e
    subst e
    rw [sp.zero] at hs
    cases hs
  obtain ⟨start', ρ, hs', hi, -, hW⟩ := poisAnn_toStraight (fun r hr => (M.given.2.1 r hr).1) h
  rw [hs] at hs'
  cases hs'
  -- the blocks with the entry moved to 0, proxies read as their bases
  have blk : ∀ k b, (HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map (renBlob (unproxy g.cond)) =
      some b → (k = 0 ∧ b = renBlob (unproxy g.cond) start) ∨
        (k ≠ 0 ∧ midView g o (flattenNeed ned) (fun _ => []) k = some b) := by
    intro k b hk
    rw [HoonMap.get_put] at hk
    by_cases c : k = 0
    · rw [if_pos c] at hk
      cases hk
      exact Or.inl ⟨c, rfl⟩
    · rw [if_neg c, HoonMap.get_del] at hk
      by_cases c2 : k = o
      · rw [if_pos c2] at hk; cases hk
      · rw [if_neg c2] at hk
        exact Or.inr ⟨c, by rw [midView_get c]; exact hk⟩
  have blk' : ∀ k b, (HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map (renBlob (unproxy g.cond)) =
      some b → ∃ k', midView g o (flattenNeed ned) (fun _ => []) k' = some b := by
    intro k b hk
    rcases blk k b hk with ⟨-, rfl⟩ | ⟨-, hm⟩
    · exact ⟨o, by rw [midView_get ho, hs]; rfl⟩
    · exact ⟨k, hm⟩
  have h1 : PoisFlatV (fun k => (HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map
      (renBlob (unproxy g.cond))) Z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o1 b j bt a hb hj hbt ha hz
      obtain ⟨k', hk'⟩ := blk' o1 b hb
      rcases blk j.there bt hbt with ⟨-, rfl⟩ | ⟨-, hm⟩
      · simp [renBlob, hpar] at ha
      · exact hZ.pass k' b j bt a hk' hj hm ha hz
    · intro o1 b q s d hb hq hs0 hd hz
      obtain ⟨k', hk'⟩ := blk' o1 b hb
      exact hZ.mov k' b q s d hk' hq hs0 hd hz
    · intro o1 b p r hb hp hr
      obtain ⟨k', hk'⟩ := blk' o1 b hb
      exact hZ.body k' b p r hk' hp hr
    · intro o1 b r hb hr
      obtain ⟨k', hk'⟩ := blk' o1 b hb
      exact hZ.fin k' b r hk' hr
  have h2 := h1.ren (f := ρ) (fun r r' e hz => hi r r' e ▸ hz)
  have e : (fun k => ((HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k).map
      (renBlob (unproxy g.cond))).map (renBlob ρ)) =
      renView (HoonMap.put (HoonMap.del g.blocks o) 0 start) (fun r => ρ (unproxy g.cond r)) := by
    funext k
    unfold renView
    cases HoonMap.get (HoonMap.put (HoonMap.del g.blocks o) 0 start) k with
    | none => rfl
    | some b => simp only [Option.map_some, renBlob_comp']
  exact ⟨_, hW _ (e ▸ poisAnn_of_flatV h2)⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.FlatMid
#check @Formalization.SkaModel.Opt.flatMid_bake
#check @Formalization.SkaModel.Opt.flatMid_straight
#print axioms Formalization.SkaModel.Opt.flatMid_bake
#print axioms Formalization.SkaModel.Opt.flatMid_straight
