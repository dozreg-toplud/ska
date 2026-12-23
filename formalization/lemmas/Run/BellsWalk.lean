import lemmas.Run.BellsDefs
import lemmas.Run.LawRun

/-! # The walk keeps the bells (track SC, 2026-12-23)

`+run` writes an op, a terminator or an entry of `soft.gen` with a bell only at a direct call
(`[%2 p q [b key]]`) or a `%mean` of the nomm it walks, with the bell of that site.  In the carried form: when
the nomm has `nommOK P` and the state has `InvS P` (`BellsB P` of the blocks, `SoftB P` of the open soft calls),
the state behind has `InvS P`.  Both modes of the model `runModel`: `runLCS2` (`mono` `|`) and `runLCHR`
(`mono` `&`: `runLCX` with the call `callLMR`).

The proofs are the lemmas `ok_foo` (the walk is ok in the sense of the class `Ok`,
`lemmas/Run/BellsCore.lean`), by the induction on the formula with the generic tactic in each case. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Bell → Prop}

set_option maxHeartbeats 3200000 in
/-- **The soft walk is ok**: by the induction on the formula; each case is the walk of its text, the recursive
calls (also those handed to `sixNextLCS` and `callLS` as runs) are the induction hypotheses. -/
theorem ok_runLCS2 [HoonMapKeys Map] : Ok.ok P (@Comp.runLCS2 S _ Map _ _) := by
  intro env _ snd _ sup _ nm
  induction nm generalizing sup <;> intro hnm goal _ region _ <;> simp only [runLCS2] <;> bl_run

/-! ## `mono` `&` -/

theorem ok_callLR : Ok.ok P (@Comp.callLR S _ Map _) := by bl_def Comp.callLR

theorem ok_monoTryLoop : Ok.ok P (@Comp.monoTryLoop Map _) := by bl_rec Comp.monoTryLoop

theorem ok_monoTryCall : Ok.ok P (@Comp.monoTryCall Map _) := by bl_def Comp.monoTryCall

theorem ok_monoBlocksR : Ok.ok P (@Comp.monoBlocksR S _ Map _) := by bl_def Comp.monoBlocksR

theorem ok_callDMR : Ok.ok P (@Comp.callDMR S _ Map _) := by bl_def Comp.callDMR

theorem ok_callLMR : Ok.ok P (@Comp.callLMR S _ Map _) := by bl_def Comp.callLMR

theorem ok_runLCHG [HoonMapKeys Map] : Ok.ok P (@Comp.runLCHG S _ Map _ _) := by bl_def Comp.runLCHG

theorem ok_runLCHR [HoonMapKeys Map] : Ok.ok P (@Comp.runLCHR S _ Map _ _) := by bl_def Comp.runLCHR

/-- **The walk of the model, both modes, is ok.** -/
theorem ok_runModel : Ok.ok P runModel := by bl_def runModel

/-- **The walk keeps the bells**, in the plain form: when the callee of every direct call and the bell of every
`%mean` of the nomm is in `P`, and so is every bell of the blocks and of the open soft calls before, then so is
every bell of the blocks and of the open soft calls behind. -/
theorem walkBells (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s s' : GenSf TM) (nex : NextL LS)
    (e : runModel mono env snd sup nm goal region s = some (nex, s')) (hnm : nommOK P nm)
    (hsup : ∀ x, sup = some x → nommOK P x)
    (hb : BellsB P s.g.blocks) (hs : SoftB P s.soft) : BellsB P s'.g.blocks ∧ SoftB P s'.soft :=
  ((ok_runModel mono (OkTriv.triv _ _) env (OkTriv.triv _ _) snd (OkTriv.triv _ _) sup hsup nm hnm goal
    (OkTriv.triv _ _) region (OkTriv.triv _ _)).keep s nex s' e ⟨hb, hs⟩).1

end Formalization.SkaModel.BL

#print axioms Formalization.SkaModel.BL.ok_runLCS2
#print axioms Formalization.SkaModel.BL.ok_runLCX
#print axioms Formalization.SkaModel.BL.walkBells
