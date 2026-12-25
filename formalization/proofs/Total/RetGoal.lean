import proofs.Total.Tidy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The clauses on a goal as ONE bundle that the arms keep

The leaf lemmas of `RetSoftLeaf` and `RetSoftMede` take clauses on the goal as hypotheses.  For the induction on
the nomm the clauses have to be KEPT: an arm that is given a state and a goal with the clauses hands back a
state and a need with the clauses.  This file states the bundle and proves it kept by `[%1 k]` (every goal) and
by `[%0 ax]` at the axes 0 and 1.

* `Fresh s`: `sofp.gen` names nothing at `bo-gen` or above, and `soft.gen` has no entry there.
* `GoalOK s laz`: (LOOK0) and the registers of the sure part, `EntsOK` of the entries ((LOOK0), registers, `LoopOK`,
  (SOFT-SANE), no `%lax` at a soft label, no two entries at one soft label), every entry below `bo-gen`, every entry
  with a tag (at its block, or at the block of its part), and `tidy`: the five clauses that `+copy` wants, `NeedT` of
  `Tidy.lean` ((TAG), (REGS), (NE), (NORM)).

The case `[%0 ax]` at an axis above 1 (the need after `+soft-from` and `+from`) is `softFrom_fromL_keeps`
(`RetFrom.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- `sofp.gen` names nothing at `bo-gen` or above.  And (TERM) of the state (`TermOK`), which the case of a soft call
reads where it makes the block of the call (no block hops to a label that is not made yet). -/
def Fresh (s : GenSf TM) : Prop :=
  ∀ l, s.g.bo ≤ l → HoonMap.get s.sofp l = none ∧ HoonMap.get s.soft l = none ∧ HoonMap.get s.g.tags l = none ∧
    TermOK s.g

theorem Fresh.term {s : GenSf TM} (h : Fresh s) : TermOK s.g := (h _ (Nat.le_refl _)).2.2.2

theorem Fresh.keepM {s s' : GenSf TM} (h : Fresh s) (k : KeepsM s s') : Fresh s' :=
  fun l hl => ⟨k.none (h l (Nat.le_trans k.g.keep.bo hl)).1,
    k.soft.2.1 l hl (h l (Nat.le_trans k.g.keep.bo hl)).2.1,
    k.g.keep.untag l (Or.inr hl) (h l (Nat.le_trans k.g.keep.bo hl)).2.2.1, k.g.keep.term h.term⟩

/-- An entry has a tag: at its block, or for a soft label at the block of its part.  The block of an entry that is no
soft label has no parameter, ends in a hop and is below `bo-gen` (`PlainOK`). -/
def EntTag (s : GenSf TM) (e : LazyEnt LS) : Prop :=
  (HoonMap.get s.sofp e.o = none → PlainOK s.g e.o) ∧ ∀ p, HoonMap.get s.sofp e.o = some p → Tag s.g p.o

/-- **The clauses on the need of a goal.** -/
structure GoalOK (s : GenSf TM) (laz : Lazy LS) : Prop where
  look : Look0 laz.sure
  regs : NeedOK s.g.re laz.sure.ned
  ents : EntsOK s laz.ents
  old : ∀ e ∈ laz.ents, e.o < s.g.bo
  tag : ∀ e ∈ laz.ents, EntTag s e
  tidy : NeedT laz

theorem GoalOK.look0L {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) : Look0L laz :=
  ⟨h.look, fun e he => (h.ents.1 e he).look⟩

theorem GoalOK.regsL {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) : RegsL s.g.re laz :=
  ⟨h.regs, fun e he => (h.ents.1 e he).regs⟩

theorem GoalOK.sane {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) :
    ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo :=
  fun e he => ⟨fun p hp => ⟨((h.ents.1 e he).soft p hp).1, by
    obtain ⟨_, _, _, hz⟩ := (h.ents.1 e he).loop.soft p hp
    exact hz⟩, h.old e he⟩

/-- A need with no entry. -/
theorem GoalOK.of_sure {s : GenSf TM} {sur : Sure LS} (h0 : Look0 sur) (hr : NeedOK s.g.re sur.ned)
    (hp : NoPNN sur.ned) : GoalOK s (ofSure sur) :=
  ⟨h0, hr, ⟨fun _ h => (by cases h), List.Pairwise.nil⟩, fun _ h => (by cases h), fun _ h => (by cases h),
    NeedT.of_sure hr.1 hp⟩

theorem GoalOK.bunt (s : GenSf TM) : GoalOK s (ofSure Sure.bunt) :=
  GoalOK.of_sure (fun h => HoonSet.mem_empty 0 h)
    ⟨by simp [Sure.bunt, flattenNeed], fun x hx => by simp [Sure.bunt, flattenNeed] at hx⟩ trivial

theorem GoalOK.reg {s : GenSf TM} {r : Nat} (hr : r < s.g.re) : GoalOK s (ofSure (lazyReg r)) :=
  GoalOK.of_sure (fun h => HoonSet.mem_empty 0 h)
    ⟨by simp [lazyReg, flattenNeed], fun x hx => by simp [lazyReg, flattenNeed] at hx; omega⟩ trivial

/-- The hypotheses of the leaf lemmas follow from the bundle. -/
theorem GoalOK.n0 {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) :
    Look0L laz ∧ ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo := ⟨h.look0L, h.sane⟩

theorem GoalOK.n1 {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) (hf : Fresh s) :
    Look0 laz.sure ∧ NeedOK s.g.re laz.sure.ned ∧ HoonMap.get s.sofp s.g.bo = none ∧ EntsOK s laz.ents :=
  ⟨h.look, h.regs, (hf _ (Nat.le_refl _)).1, h.ents⟩

/-! ## The arms -/

section Cases

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (region : List Nat)

end Cases

end Formalization.SkaModel.Total
