import lemmas.Link.RunSM
import lemmas.Link.RunSMDrop
import lemmas.Link.GrowSf
import lemmas.Link.Drv.RunForm
import lemmas.Total.RetRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The trap of `+run` over a run `RR`: what the two values of `mono` hand to the generic case (track RUM, run one)

The case lemmas of the trap of `+run` that do not read `mono` are generated ONCE (`tools/linkgen/spec-rum.txt`, the
entries `..$@R..`): the model is `stepS (env e0) snd (RR e0)` (`lemmas/Total/RetRun.lean`), the text of the walk with
every call of `$` replaced by a run `RR e0`, and the flag `mono` is a binder.  A case takes

* `W : RunLawsM Le P E env e0` (the fields of the environment that do not change with the cache),
* `hRR`: the monotony of the run `RR` in the environment,

and concludes with `Grow (fun e => stepS (env e) snd (RR e) ..)`.  Here are the two instances:

* mono `|`: `RR := fun e => runLCS2 (env e) snd`; `hRR` is `RunLaws.monoRR`, the laws are `W.toM`, and the
  conclusion is the walk's by `Grow.stepS2` (`runLCS2_step`);
* mono `&`: `RR := fun e => runSM (env e) snd` (`lemmas/Link/RunSM.lean`); `hRR` is `RunLawsM.monoSM`, and the
  conclusion is the run's by `Grow.stepSM` (`runSM_step`: every nomm but the direct call and `%mean`).

No model of the compiler is opened.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

variable {ε κ : Type}
variable {Le : ε → ε → Prop} {P : κ → Prop} {E : κ → ε} {env : ε → CallEnv} {e0 : ε}

/-- **`hRR` at mono `|`**: the walk `runLCS2` grows with the environment. -/
theorem RunLaws.monoRR (W : RunLaws Le P E env e0) (snd : Nomm → NeedOrd → Bool) :
    ∀ (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (e e' : ε), Le e e' →
      SLe (runLCS2 (Map := TM) (env e) snd sup nm goal region) (runLCS2 (env e') snd sup nm goal region) :=
  fun sup nm goal region e e' h => runLCS2_le (W.le e e' h) snd nm sup goal region

/-- **`hRR` at mono `&`**: the run `runSM` grows with the environment. -/
theorem RunLawsM.monoSM (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) :
    ∀ (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS) (region : List Nat) (e e' : ε), Le e e' →
      SLe (runSM (env e) snd sup nm goal region) (runSM (env e') snd sup nm goal region) :=
  fun sup nm goal region e e' h => runSM_le (W.le e e' h) snd nm sup goal region

/-- The generic case's model at mono `|` is the walk, in every environment. -/
theorem stepS_fun2 (env : ε → CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) :
    (fun e => stepS (env e) snd (runLCS2 (env e) snd) sup nm goal region) =
      (fun e => runLCS2 (env e) snd sup nm goal region) :=
  funext fun e => (runLCS2_step (env e) snd sup nm goal region).symm

/-- The generic case's model at mono `&` is the run `runSM`, in every environment (not the direct call, not
`%mean`). -/
theorem stepS_funM (env : ε → CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat)
    (h2 : ∀ p q b key, nm ≠ Nomm.n2 p q (some (b, key))) (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k) :
    (fun e => stepS (env e) snd (runSM (env e) snd) sup nm goal region) =
      (fun e => runSM (env e) snd sup nm goal region) :=
  funext fun e => (runSM_step sup nm goal region h2 hm).symm

/-- **The conclusion of a generic case, at mono `|`.** -/
theorem Grow.stepS2 {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop} {r : NextL LS × GenSf TM}
    (h : Grow (fun e => stepS (env e) snd (runLCS2 (env e) snd) sup nm goal region) g t B r) :
    Grow (fun e => runLCS2 (env e) snd sup nm goal region) g t B r := by
  rw [stepS_fun2] at h
  exact h

/-- **The conclusion of a generic case, at mono `&`.** -/
theorem Grow.stepSM {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop} {r : NextL LS × GenSf TM}
    (h2 : ∀ p q b key, nm ≠ Nomm.n2 p q (some (b, key))) (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k)
    (h : Grow (fun e => stepS (env e) snd (runSM (env e) snd) sup nm goal region) g t B r) :
    Grow (fun e => runSM (env e) snd sup nm goal region) g t B r := by
  rw [stepS_funM env snd sup nm goal region h2 hm] at h
  exact h

/-- The same, backwards (an induction hypothesis of the trap at `runSM` handed to a part of a generic case is used
as it stands; this direction serves the gate, whose model is the run). -/
theorem Grow.ofStepSM {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop} {r : NextL LS × GenSf TM}
    (h2 : ∀ p q b key, nm ≠ Nomm.n2 p q (some (b, key))) (hm : ∀ p b q body k, nm ≠ Nomm.mean p b q body k)
    (h : Grow (fun e => runSM (env e) snd sup nm goal region) g t B r) :
    Grow (fun e => stepS (env e) snd (runSM (env e) snd) sup nm goal region) g t B r := by
  rw [stepS_funM env snd sup nm goal region h2 hm]
  exact h

end Formalization.Link

#print axioms Formalization.Link.RunLaws.monoRR
#print axioms Formalization.Link.RunLawsM.monoSM
#print axioms Formalization.Link.Grow.stepS2
#print axioms Formalization.Link.Grow.stepSM
#print axioms Formalization.Link.Grow.ofStepSM
