import lemmas.Run.DropWalk
import lemmas.Run.LawRun
import lemmas.Run.Model.Ska.Member
import lemmas.Link.SfForm

/-! # The run model keeps the mode of `gen` (helper k24, 2026-12-24)

The walk `lemmas/Run/DropWalk.lean` in the form of the linking side (`KeepsDropS`), and the mode behind `+run` at
the state a compile starts from (the hypothesis `hd1` of `memDone_steps`, `lemmas/Link/Drv/MemModel.lean`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Link
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The run model keeps `drop`.** -/
instance keepsDropS_runLCS2 {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S)
    (region : List Nat) : KeepsDropS (runLCS2 env snd sup nm goal region : CMS Map (NextL S)) :=
  ⟨fun s r h => DK.runLCS2_drop env snd sup nm goal region s r.2 r.1 h⟩

/-- **`drop` is `|` behind `+run` at the first state of a compile.** -/
theorem runModel_drop_gen0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS)
    (s1 : GenSf TM) :
    runModel false env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → s1.g.drop = false :=
  fun h => (DK.runLCS2_drop env snd none nm CGoalL.done [] _ s1 nex h).trans rfl

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.keepsDropS_runLCS2
#print axioms Formalization.SkaModel.RunSpec.runModel_drop_gen0
