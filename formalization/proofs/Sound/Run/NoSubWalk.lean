import proofs.Sound.Run.NoSubDefs

/-! # The soft walk writes no call by subject

`walkNoSub`: `+run` in the soft mode (`mono` `|`, the model `runLCS2`) keeps `¬ BySub`: it writes no terminator
`%jsp` / `%jsf`, no op `%csl` / `%csf`, and every `%csm` it writes has a CELL memo key (the persistently
memoized call, `keyBlockS`).  No hypothesis on the environment, the formula, the goal or the state.

The proof is the lemma `ok_runLCS2` (the walk is ok in the sense of the class `Ok`, `proofs/Sound/Run/NoSubCore.lean`),
by the induction on the formula with the generic tactic in each case; the callees are the lemmas of
`proofs/Sound/Run/NoSubPrim.lean` and `proofs/Sound/Run/NoSubDefs.lean`. -/

namespace Formalization.SkaModel.NS

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

set_option maxHeartbeats 3200000 in
/-- **The soft walk is ok**: by the induction on the formula; each case is the walk of its text, the recursive
calls (also those handed to `sixNextLCS` and `callLS` as runs) are the induction hypotheses. -/
theorem ok_runLCS2 [HoonMapKeys Map] : Ok.ok (@Comp.runLCS2 S _ Map _ _) := by
  intro env _ snd _ sup _ nm _
  induction nm generalizing sup <;> intro goal _ region _ <;> simp only [runLCS2] <;> ns_run

/-- The soft walk keeps `NoSubB`, for any look set and any map. -/
theorem walkNoSubB [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL S) (region : List Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup nm goal region s = some (nex, s')) (h : NoSubB s.g.blocks) : NoSubB s'.g.blocks :=
  ((ok_runLCS2 env (OkTriv.triv _) snd (OkTriv.triv _) sup (OkTriv.triv _) nm (OkTriv.triv _) goal
    (OkTriv.triv _) region (OkTriv.triv _)).keep s nex s' e h).1

end Formalization.SkaModel.NS

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The soft walk writes no call by subject.** -/
theorem walkNoSub (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (region : List Nat) (s s' : GenSf TM) (nex : NextL LS) :
    runLCS2 env snd sup nm goal region s = some (nex, s') → ¬ BySub s → ¬ BySub s' :=
  fun e h => (not_bySub_iff s').2 (NS.walkNoSubB env snd sup nm goal region s s' nex e ((not_bySub_iff s).1 h))

end Formalization.SkaModel.RunSpec
