import lemmas.Run.DropDefs
import lemmas.RunS.RunKeepsDrop
import lemmas.Run.Model.Ska.CompRingRunH

/-! # The walk at `mono` `&` keeps the mode of `gen` (track MONO, run one, 2026-12-24)

`+run` at `mono` `&` (the model `runLCHR .. true`: `runLCX` with the call `callLMR`) leaves the field `drop`
(`mode.gen`) as it was; so behind the walk of `+compile-unary`, which starts at `gen0`, it is `|`.  The fact for
`mono` `|` is `runModel_drop_gen0` of `lemmas/RunS/RunKeepsDrop.lean`; this file adds the lemmas `ok_foo` of the
kit `lemmas/Run/DropDefs.lean` for the definitions of the direct call at `mono` `&`
(`lemmas/Run/Model/Ska/CompRingCall.lean`, `CompDirectM.lean`) and the two corollaries.  No hypothesis on the
environment, the formula, the goal or the state. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.DK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Link
open Formalization.SkaModel.Raw.RawStGenCheck

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

theorem ok_callLR : Ok.ok (@Comp.callLR S _ Map _) := by dk_def Comp.callLR

theorem ok_monoTryLoop : Ok.ok (@Comp.monoTryLoop Map _) := by dk_rec Comp.monoTryLoop

theorem ok_monoTryCall : Ok.ok (@Comp.monoTryCall Map _) := by dk_def Comp.monoTryCall

theorem ok_monoBlocksR : Ok.ok (@Comp.monoBlocksR S _ Map _) := by dk_def Comp.monoBlocksR

theorem ok_callDMR : Ok.ok (@Comp.callDMR S _ Map _) := by dk_def Comp.callDMR

theorem ok_callLMR : Ok.ok (@Comp.callLMR S _ Map _) := by dk_def Comp.callLMR

/-- The walk with hints and rings keeps `drop`, either value of `mono`, any look set and any map. -/
theorem runLCHR_drop [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool)
    (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (g g' : Comp.Gen Map) (nex : NextL S)
    (e : runLCHR env snd mono sup nm goal region g = some (nex, g')) : g'.drop = g.drop :=
  (ok_runLCX env (OkTriv.triv _) (callLMR env mono) (ok_callLMR env (OkTriv.triv _) mono (OkTriv.triv _))
    (some (snd, mono)) (OkTriv.triv _) sup (OkTriv.triv _) nm (OkTriv.triv _) goal (OkTriv.triv _) region
    (OkTriv.triv _)).keep g nex g' e

end Formalization.SkaModel.DK

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Link
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **`drop` is `|` behind `+run` at `mono` `&` from the first state of a compile.** -/
theorem runModel_true_drop_gen0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS)
    (s1 : GenSf TM) :
    runModel true env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → s1.g.drop = false := by
  intro h
  have h' : liftS (runLCHR (S := LS) (Map := TM) env snd true none nm CGoalL.done []) (GenSf.ofGen gen0) =
      some (nex, s1) := h
  exact ((DK.ok_liftS ⟨fun g a g' e => DK.runLCHR_drop env snd true none nm CGoalL.done [] g g' a e⟩).keep _ nex s1
    h').trans rfl

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.DK.ok_callLMR
#print axioms Formalization.SkaModel.DK.runLCHR_drop
#print axioms Formalization.SkaModel.RunSpec.runModel_true_drop_gen0
