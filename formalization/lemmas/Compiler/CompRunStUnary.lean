import lemmas.Compiler.CompRunStSixSoft
import lemmas.Compiler.CompRunStFive
import lemmas.Compiler.CompRunStRes

/-! # `%3` and `%4` of `+run` on any run state `M : RunSt` (track K39)

The two cases (lines 4091 to 4141 of `desk/lib/nock-compilation.hoon`) have ONE part: a head by the
goal, then `p` into a fresh register's goal, in tail position.  Only the `%next` branch of the head
reads `soft.gen` (through `+collapse-lazy-atom`); under `%pick` and `%done` it is `+re` and `+emit`.
The model text is stated ONCE on `M : RunSt` with `+collapse-lazy-atom` a parameter `cla`:

* `fourM`, `threeM`: the cases (at `MS` with `collapseLazyAtomLS` they ARE the cases of `runLCS2`:
  `runLCS2_n4`, `runLCS2_n3`, at every goal);
* `fourM_done`, `fourM_pick`, `threeM_done`, `threeM_pick`: the head as one step;
* **`linkM_four`**, **`linkM_three`**: the pill's case against the model, from the link of `p` at
  the goals of a register;
* **`res_fourM`**, **`res_threeM`**: the result `GRes`, from the result of `p` at those goals.

Since track M15 `fourM`, `threeM`, their steps, `linkM_four`, `linkM_three` (and `ClaAt`, `ClaRes`,
`forlG`, `forl_apply` of `CompRunStFive.lean`) are in `CompRunStLeaf.lean`, under the first copy of
the cases (`CompRunLeafL.lean`), so that every copy is an instance (`linkT_four`, `linkT_three`);
this file keeps the results and the cases of `runLCS2`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The cases of `runLCS2` -/

/-- **The case `%4` of `runLCS2` is `fourM` at `MS`** with `collapseLazyAtomLS`, at EVERY goal. -/
theorem runLCS2_n4 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n4 p) goal region
      = fourM MS collapseLazyAtomLS (runLCS2 env snd sup p) goal region := by
  cases goal <;> simp only [runLCS2, fourM, lift_S] <;> rfl

/-- **The case `%3` of `runLCS2` is `threeM` at `MS`** with `collapseLazyAtomLS`, at EVERY goal. -/
theorem runLCS2_n3 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n3 p) goal region
      = threeM MS collapseLazyAtomLS (runLCS2 env snd sup p) goal region := by
  cases goal <;> simp only [runLCS2, threeM, lift_S] <;> rfl

end Compiler
end Formalization

#check @Formalization.Compiler.fourM
#check @Formalization.Compiler.threeM
#check @Formalization.Compiler.linkM_four
#check @Formalization.Compiler.linkM_three
#check @Formalization.Compiler.res_fourM
#check @Formalization.Compiler.res_threeM
#check @Formalization.Compiler.runLCS2_n4
#check @Formalization.Compiler.runLCS2_n3
#print axioms Formalization.Compiler.linkM_four
#print axioms Formalization.Compiler.linkM_three
#print axioms Formalization.Compiler.res_fourM
#print axioms Formalization.Compiler.res_threeM
#print axioms Formalization.Compiler.runLCS2_n4
#print axioms Formalization.Compiler.runLCS2_n3
#check @Formalization.Compiler.threeM_next_ne
#check @Formalization.Compiler.threeM_next_fail
#check @Formalization.Compiler.threeM_next_none
#check @Formalization.Compiler.threeM_next_some
