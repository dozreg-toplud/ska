import lemmas.Run.DropDefs

/-! # The soft walk keeps the mode of `gen` (helper k24, 2026-12-24)

`+run` in the soft mode (the model `runLCS2`) leaves the field `drop` (`mode.gen`) as it was.  No hypothesis on
the environment, the formula, the goal or the state.  The forms for the callers (`KeepsDropS`, `runModel`) are
in `lemmas/RunS/RunKeepsDrop.lean`. -/

namespace Formalization.SkaModel.DK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

set_option maxHeartbeats 3200000 in
/-- By the induction on the formula; the recursive calls (also those handed over as runs) are the induction
hypotheses. -/
theorem ok_runLCS2 [HoonMapKeys Map] : Ok.ok (@Comp.runLCS2 S _ Map _ _) := by
  intro env _ snd _ sup _ nm _
  induction nm generalizing sup <;> intro goal _ region _ <;> simp only [runLCS2] <;> dk_run

/-- The soft walk keeps `drop`, for any look set and any map. -/
theorem runLCS2_drop [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm)
    (nm : Nomm) (goal : CGoalL S) (region : List Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup nm goal region s = some (nex, s')) : s'.g.drop = s.g.drop :=
  (ok_runLCS2 env (OkTriv.triv _) snd (OkTriv.triv _) sup (OkTriv.triv _) nm (OkTriv.triv _) goal
    (OkTriv.triv _) region (OkTriv.triv _)).keep s nex s' e

end Formalization.SkaModel.DK

#print axioms Formalization.SkaModel.DK.ok_runLCS2
#print axioms Formalization.SkaModel.DK.runLCS2_drop
