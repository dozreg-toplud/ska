import proofs.Sound.Run.ArDefs
import proofs.Sound.Run.LawRun

/-! # The walk keeps the counts of the calls

`+run` writes a call by arguments or a `%hmp`, or an entry of `soft.gen` of the kinds `%call` and `%tail`, only at
a direct call (`[%2 p q ~ b key a]`) or a `%mean` of the nomm it walks, with the registers that
`+need-ord-alloc-regs` gave for the need of the callee in the environment.  In the carried form: when the
environment is ok for `P` (`envOK`: `P` holds of every bell with a need, at the number of registers of the need, and
`sof` is false at the need `this`) and the state has `InvS P`, the state behind has `InvS P`.  Both modes of the
model `runModel`: `runLCS2` (`mono` `|`) and `runLCHR` (`mono` `&`: `runLCX` with the call `callLMR`).

The proofs are the lemmas `ok_foo`, by the generic tactic; what it leaves at a place that writes a call is closed by
`ar_site` (`ArDefs.lean`). -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.AR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Bell → Nat → Prop}

/-- The walk with no soft calls at a constant, which the soft walk runs at `%1`: no call is written. -/
theorem ok_runLC_n1 [HoonMapKeys Map] (env : CallEnv) (k : Noun) (goal : CGoalL S) (region : List Nat) :
    Keeps P (InvG P) (Comp.runLC (Map := Map) env (Nomm.n1 k) goal region) := by
  simp only [Comp.runLC, Comp.runLCG, Comp.runLCX]
  ar_run

set_option maxHeartbeats 3200000 in
/-- **The soft walk is ok**: by the induction on the formula; each case is the walk of its text, the recursive
calls (also those handed to `sixNextLCS` and `callLS` as runs) are the induction hypotheses. -/
theorem ok_runLCS2 [HoonMapKeys Map] : Ok.ok P (@Comp.runLCS2 S _ Map _ _) := by
  intro env _ snd _ nm
  induction nm <;> intro hnm goal _ region _ <;> simp only [runLCS2] <;> ar_run
  all_goals first
    | exact ok_runLC_n1 _ _ _ _
    | ar_site
    | (have hk := ‹meanKonst _ _ = Option.none›; simp only [hk] at *; ar_site)

/-! ## `mono` `&` -/

theorem ok_callLR : Ok.ok P (@Comp.callLR S _ Map _) := by
  ar_def Comp.callLR
  all_goals ar_site

theorem ok_monoTryLoop : Ok.ok P (@Comp.monoTryLoop Map _) := by ar_rec Comp.monoTryLoop

theorem ok_monoTryCall : Ok.ok P (@Comp.monoTryCall Map _) := by ar_def Comp.monoTryCall

/-- **The call blocks with `mono` `&`**: the tail jump by arguments (no key) and the call op by arguments are
handed as ok; the other two are of the whole subject. -/
theorem ok_monoBlocksR (b : Bell) (rin : Option Ring) (key : Option Noun) (subNed : Need) (goal : CGoalL S)
    (ret : Rets) (hj : key = Option.none → P b (flattenNeed subNed).length)
    (hc : ∀ pro, opOK P (callOpR b rin key Option.none (flattenNeed subNed) pro)) :
    Keeps P (InvG P) (Comp.monoBlocksR (Map := Map) b rin key subNed goal ret) := by
  unfold Comp.monoBlocksR
  ar_run
  all_goals first | exact hj rfl | exact ⟨hc _, ok_rtls _⟩ | exact hc _

theorem ok_callDMR : Ok.ok P (@Comp.callDMR S _ Map _) := by
  ar_def Comp.callDMR
  · have hk := ‹_ = Option.none›
    subst hk
    ar_site
  · ar_site

theorem ok_callLMR : Ok.ok P (@Comp.callLMR S _ Map _) := by ar_def Comp.callLMR

theorem ok_runLCHG [HoonMapKeys Map] : Ok.ok P (@Comp.runLCHG S _ Map _ _) := by ar_def Comp.runLCHG

theorem ok_runLCHR [HoonMapKeys Map] : Ok.ok P (@Comp.runLCHR S _ Map _ _) := by ar_def Comp.runLCHR

/-- **The walk of the model, both modes, is ok.** -/
theorem ok_runModel : Ok.ok P runModel := by ar_def runModel

/-- **The walk keeps the counts of the calls**, in the plain form: in an environment that is ok for `P`, when
every call by arguments of the blocks and every open soft call before has its count in `P`, so has every one
behind. -/
theorem walkSites (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s s' : GenSf TM) (nex : NextL LS)
    (e : runModel mono env snd nm goal region s = some (nex, s')) (henv : envOK P env)
    (hb : SitesB P s.g.blocks) (hs : SoftsB P s.soft) : SitesB P s'.g.blocks ∧ SoftsB P s'.soft :=
  ((ok_runModel mono (OkTriv.triv _ _) env henv snd (OkTriv.triv _ _) nm (OkTriv.triv _ _) goal
    (OkTriv.triv _ _) region (OkTriv.triv _ _)).keep s nex s' e ⟨hb, hs⟩).1

end Formalization.SkaModel.AR
