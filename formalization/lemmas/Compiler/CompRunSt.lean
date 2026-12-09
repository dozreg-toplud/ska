import lemmas.Compiler.CompRunRClass
import lemmas.Compiler.CompRunStDef

/-! # One text for the two shapes of the run link: the state of the model as a parameter (track K14)

The pill link of `+run` has two shapes.  `CompRunAtXT` (`CompCalleeComp.lean`) is against a model
in `CM` (the state is the `Gen`), from a rest with no soft key.  `CompRunAtXTS`
(`CompSccLoopSoft.lean`) is against a model in `CMS` (the state is the `Gen` and the soft map),
from a rest whose `soft` is the noun of the model's soft map.  A case of `+run` that does not
itself read `soft.gen` (a hint, `%7`, the constant `%mean`) has the same proof in both.  So such
a case is stated ONCE, against a `RunSt`:

(`RunSt`, `RunSt.lift`, `MT`, `lift_T` are defined in `CompRunStDef.lean` since track K19; `LinkM`,
`linkM_congr`, `YOkM`, `YOkM.step` in `CompRunStTen.lean` and `yOkM_T` in `CompRunTBase.lean` since
track M15, so that the case `%10` is stated once under its first copy.)

* `RunSt`: the state type `σ` of a model with its `Gen` (`g`, `up`), what the link asks of the
  rest at a state (`pre`) and the rest it gives back at the final state (`out`);
* `RunSt.lift`: a step of `CM` in the model's monad (`liftS` at `MS`, the step itself at `MT`);
* `MT`: the instance of `CompRunAtXT` (`MS`, the instance of `CompRunAtXTS`, is in
  `CompRunSoftChain2.lean`, above the soft model);
* `LinkM`: the link; `linkM_T`: at `MT` it is `CompRunAtXT`, by `Iff.rfl`;
* `YOkM`: what the threading asks of `X` and `Y` (`YOk` at `MT`, `YOkS` at `MS`);
  `YOkM.step`: the three facts a case needs after a sub-run. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

theorem linkM_T {ctx : Noun} {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {g : Gen (TreapMap mugF)} :
    LinkM MT R ctx X Y n goal region g ↔ CompRunAtXT R ctx X Y n goal region g := Iff.rfl

end Compiler
end Formalization
