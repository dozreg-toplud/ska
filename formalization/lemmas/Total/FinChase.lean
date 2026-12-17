import lemmas.Total.Ret

/-! # What makes `+chase` end in the finish (track TOT, run three, 2026-12-17)

`+to-straight` chases every jump of every terminator past the bypassable blocks (Hoon `++  chase`, `++  chase-fin`).
`+chase` has three crash sites and one loop:

* `(~(got by blocks) there.j)`: the target of the jump is a block;
* `?>  ?=(~ args.j)`: a jump into a bypassable block carries no argument;
* the loop follows the `%hop` of a bypassable block.

`StOK.acyc` of track RN1 is a rank that falls along `finTargets`, the targets of the terminators that jump.
`+chase-fin` ALSO chases the label of a `[%bom `o]` (the case `%bom` of `++  chase-fin`), and `finTargets` of a
`%bom` is empty, so the first step of that chase is not along `finTargets`.  What makes it end: the label of the
`%bom` is a block (the clause `bom` below, of the kind of `StOK.lab`), and from that block on every step of the
chase is along the `%hop` of a block, which IS in `finTargets`, so the rank falls.  No new clause on the rank.

`ChaseOK` is the invariant of the block graph that the proof of the finish owes at `+to-straight`: `tgt` and
`bom` for the `got`, `acyc` for the loop.  `ChaseOK.wf`: the relation "is a jump target of" is well founded, the
induction principle of every chase, from a jump target and from the label of a `%bom` alike.  (The assertion on
the arguments is the arity of a jump against the parameters of its target; it is not stated here.)

Executed on the instrumented Hoon of the round of 2026-12-17 (report 6.1): at `+to-straight` of 10,904 compiled
functions no cycle along the targets, every target and every `%bom` label a block, 207,724 chases simulated (the
`%bom` labels among them), none longer than the number of blocks, the assertion never false.

No model of the finish builds on this head (`lemmas/Ska/CompTop.lean`, where `chase` and `chaseFin` are, imports
`lemmas/Ska/CompModel.lean`), so the totality of `chase` itself is owed with that model.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The label of a `[%bom `o]`. -/
def bomLabel : Termin → Option Nat
  | Termin.bom (some x) => some x
  | _ => none

/-- The clauses of the block graph that `+chase` and `+chase-fin` need. -/
structure ChaseOK (g : Gen TM) : Prop where
  tgt : ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, (HoonMap.get g.blocks t).isSome = true
  bom : ∀ o b x, HoonMap.get g.blocks o = some b → bomLabel b.fin = some x →
    (HoonMap.get g.blocks x).isSome = true
  acyc : ∃ rank : Nat → Nat, ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o

/-- The steps of a chase are well founded: also from the label of a `%bom`, whose first step lands on a block. -/
theorem ChaseOK.wf {g : Gen TM} (h : ChaseOK g) :
    WellFounded (fun t o => ∃ b, HoonMap.get g.blocks o = some b ∧ t ∈ finTargets b.fin) := by
  obtain ⟨rank, hr⟩ := h.acyc
  exact Subrelation.wf (fun {t o} ⟨b, hb, ht⟩ => hr o b hb t ht) (InvImage.wf rank Nat.lt_wfRel.wf)

/-- From a block of the graph, every block that a chase can reach is a block of the graph. -/
theorem ChaseOK.reach {g : Gen TM} (h : ChaseOK g) {o : Nat} {b : Blob} (hb : HoonMap.get g.blocks o = some b)
    {t : Nat} (ht : t ∈ finTargets b.fin) : ∃ b', HoonMap.get g.blocks t = some b' :=
  Option.isSome_iff_exists.mp (h.tgt o b hb t ht)

end Formalization.SkaModel.Total
