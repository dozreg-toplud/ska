import lemmas.Glue.DirFrag

/-!
# The `+past-fork` row: the candidate test of the class's `%6` (track BP1, 2026-12-09; DEFINITION only)

`DirFragDone` is asked at 4,640 of B22's 12,714 calling harness nomms because a `%6` test calls
(`checks/Glue/BakeDirPast.lean`): the test of `NextAnn.n6`, `NextAnn.six` and `HalfAnn.n6`
(`Glue/DirFrag.lean`) is pure of `shapeOK`.  A calling test is hinted, so after `+sect` the run binds
each branch's need at its own label (`pastFork`: the one fork `[[y l0] [n l1]]` becomes
`[[y [bunt ~ [y l0]]] [n [bunt ~ [n l1]]]]`); the frame, the steps and the semantics of the class
held at all 4,128 nomms the widened test takes in (`BakeDirPast`, section `The contract`).

`SixPart hd` is the candidate: a part of a `%6` of the class, pure of `shapeOK` with `hd`, or a
`TailAnn` chain without `%6` that calls at an axis and is not pure.  It GENERALIZES `SixBr`
(`SixBr = SixPart headF`, the same two cases) and gives the widened test (`SixPart (fun _ => true)`).
The B line should replace `SixBr` by it (one inductive with the parameter, not a copy) and take the
test of `NextAnn.n6`, `NextAnn.six` (with `SixHead`'s `c.pure = true` dropped) and `HalfAnn.n6` in
`SixPart (fun _ => true)`.  Nothing uses it yet.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp

/-- **A part of a `%6` of the class** (CANDIDATE, track BP1): pure of `shapeOK` with `hd`, or a calling
`TailAnn` chain without `%6` calling at an axis, not pure.  `SixBr` is the instance at `headF`; the
test of the `+past-fork` row is the instance at `fun _ => true` (a call in the test). -/
inductive SixPart (hd : Nomm → Bool) (lib : Lib) (code : Bell → Option Nomm) (env : CallEnv) :
    (Noun → Prop) → Noun → Nomm → Prop
  | pure {P f nm} : Annot lib code P f nm → nm.pure = true → Comp.shapeOK nm = true → hd nm = true →
      SixPart hd lib code env P f nm
  | call {P f nm} : TailAnn lib code env P f nm → sixCount nm = 0 → callsAt0 nm = true → nm.pure = false →
      SixPart hd lib code env P f nm

#check @SixPart
#check @SixPart.pure
#check @SixPart.call

end Glue
end SkaModel
end Formalization
