import lemmas.Link.RunSM
import lemmas.RunS.RunKeepsDrop
import lemmas.Run.DropDefs

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The run `runSM` keeps the mode of `gen` (track RUM, run one, 2026-12-24)

A generic case of the trap of `+run` (the entries `..$@R..` of `tools/linkgen/spec-rum.txt`) with a recursive call
needs, at the state the call returned, the fact `drop = false` (the next call's link asks it).  For the walk
`runLCS2` it is helper k24's `DK.runLCS2_drop` (`lemmas/Run/DropWalk.lean`), in the linking form the instance
`keepsDropS_runLCS2` (`lemmas/RunS/RunKeepsDrop.lean`).  Here the same for `runSM` (`lemmas/Link/RunSM.lean`), by
k24's tactic `dk_run`: one lemma `DK.ok_NAME` per definition that `runSM` adds to the walk's call tree.
-/

namespace Formalization.SkaModel.DK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

theorem ok_monoTryLoop : Ok.ok (@Comp.monoTryLoop TM _) := by dk_rec Comp.monoTryLoop

theorem ok_monoTryCall : Ok.ok (@Comp.monoTryCall TM _) := by dk_def Comp.monoTryCall

theorem ok_monoBlocksRS : Ok.ok Total.monoBlocksRS := by dk_def Total.monoBlocksRS

theorem ok_callDMS : Ok.ok Total.callDMS := by dk_def Total.callDMS

set_option maxHeartbeats 3200000 in
/-- By the induction on the formula, as `ok_runLCS2`. -/
theorem ok_runSM : Ok.ok Total.runSM := by
  intro env _ snd _ sup _ nm _
  induction nm generalizing sup <;> intro goal _ region _ <;> simp only [Total.runSM] <;> dk_run

/-- The run at `mono` `&` keeps `drop`. -/
theorem runSM_drop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s s' : GenSf TM) (nex : NextL LS)
    (e : Total.runSM env snd sup nm goal region s = some (nex, s')) : s'.g.drop = s.g.drop :=
  (ok_runSM env (OkTriv.triv _) snd (OkTriv.triv _) sup (OkTriv.triv _) nm (OkTriv.triv _) goal
    (OkTriv.triv _) region (OkTriv.triv _)).keep s nex s' e

end Formalization.SkaModel.DK

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Link
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

/-- **The mode fact of the run at `mono` `&`, in the linking form** (what `l2_dropsS` reads). -/
instance keepsDropS_runSM (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) : KeepsDropS (runSM env snd sup nm goal region) :=
  ⟨fun s r h => DK.runSM_drop env snd sup nm goal region s r.2 r.1 h⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.DK.ok_runSM
#print axioms Formalization.SkaModel.Total.keepsDropS_runSM
