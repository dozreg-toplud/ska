import proofs.Total.Ret

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # What makes `+chase` end in the finish

`+to-straight` chases every jump of every terminator past the bypassable blocks (Hoon `++  chase`, `++  chase-fin`).
`+chase` has three crash sites and one loop:

* `(~(got by blocks) there.j)`: the target of the jump is a block;
* `?>  ?=(~ args.j)`: a jump into a bypassable block carries no argument;
* the loop follows the `%hop` of a bypassable block.

`StOK.acyc` is a rank that falls along `finTargets`, the targets of the terminators that jump.  `+chase-fin` ALSO
chases the label of a `[%bom `o]` (the case `%bom` of `++ chase-fin`), and `finTargets` of a `%bom` is empty, so the
first step of that chase is not along `finTargets`. What makes it end: the label of the `%bom` is a block (the clause
`bom` below, of the kind of `StOK.lab`), and from that block on every step of the chase is along the `%hop` of a
block, which IS in `finTargets`, so the rank falls. No new clause on the rank.

`ChaseOK` is the invariant of the block graph that the proof of the finish owes at `+to-straight`: `tgt` and
`bom` for the `got`, `acyc` for the loop.  `ChaseOK.wf`: the relation "is a jump target of" is well founded, the
induction principle of every chase, from a jump target and from the label of a `%bom` alike.  (The assertion on
the arguments is the arity of a jump against the parameters of its target; it is not stated here.)

The totality of `chase` itself is `chase_ret` (`FinStraight.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The clauses of the block graph that `+chase` and `+chase-fin` need. -/
structure ChaseOK (g : Gen TM) : Prop where
  tgt : ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, (HoonMap.get g.blocks t).isSome = true
  bom : ∀ o b x, HoonMap.get g.blocks o = some b → bomLabel b.fin = some x →
    (HoonMap.get g.blocks x).isSome = true
  acyc : ∃ rank : Nat → Nat, ∀ o b, HoonMap.get g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o

end Formalization.SkaModel.Total
