import proofs.Sound.Run.RetsEmitDefs
import proofs.Sound.Run.LawRun

/-! # The walk keeps the clause of products in parts

Both modes of `runModel`: `runLCS2` (`mono` `|`) at the shape `env.mine`, `runLCHR` (`mono` `&`) at the shape `~`.  The
table of shapes is the one that `+callee-rets` reads (`EnvR`); nothing is asked of the nomm. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Par}

set_option maxHeartbeats 3200000 in
/-- **The soft walk**, by the induction on the formula. -/
theorem ok_runLCS2 [HoonMapKeys Map] {env : CallEnv} (he : EnvR P env) (hm : env.mine = P.s)
    {snd : Nomm → NeedOrd → Bool} (nm : Nomm) (goal : CGoalL S) (region : List Nat) :
    Keeps P (InvS P) (Comp.runLCS2 env snd nm goal region : CMS Map (NextL S)) := by
  induction nm generalizing goal region <;> simp only [runLCS2] <;> rw_run <;>
    first
    | rw_mine hm
    | exact ok_runLC_n1 fun _ => hm.symm.trans ‹_›
    | exact ok_runLC_n1 fun e => absurd e ‹_›
    | exact absurd (‹2 = 0› : 2 = 0) (by decide)

/-! ## `mono` `&` -/

theorem ok_monoTryLoop : Ok.ok P (@Comp.monoTryLoop Map _) := by rw_rec Comp.monoTryLoop

theorem ok_monoTryCall : Ok.ok P (@Comp.monoTryCall Map _) := by rw_def Comp.monoTryCall

/-- The blocks of a call from the code by the whole subject: the shape `ret` is that of the callee, and this
function returns one noun. -/
theorem ok_monoBlocksR (h1 : P.s = Rets.one) {b : Bell} {rin : Option Ring} {key : Option Noun} {subNed : Need}
    {goal : CGoalL S} {ret : Rets} (h : match key with | Option.none => P.R b = ret | some _ => ret = Rets.one) :
    Keeps P (InvG P) (Comp.monoBlocksR b rin key subNed goal ret : CM Map (Nat × Nat)) := by
  unfold Comp.monoBlocksR
  dsimp only
  split
  · rw_run
  · refine Keeps.bind (ok_simpleNextL fun _ => h1) fun nex _ => Keeps.bind (ok_kerf _ (OkTriv.triv _ _)) fun x _ => ?_
    obtain ⟨out, pro⟩ := x
    refine Keeps.bind ok_re fun merged _ => Keeps.bind ok_re fun subPes _ =>
      Keeps.bind (ok_emit _ ⟨rfl, rfl⟩) fun merge _ => Keeps.bind ok_re fun proPes _ =>
      bind_retsRegs fun regs _ hv => bind_lest fun y _ hy => ?_
    obtain ⟨r0, rest⟩ := y
    refine Keeps.bind (ok_wholeOf _ trivial _ (OkTriv.triv _ _)) fun z hz => ?_
    obtain ⟨kon, proOpt⟩ := z
    have hl : rest.length + 1 = ret.size := by rw [← hv, hy]; rfl
    have hb := callBody P (rin := rin) (subV := flattenNeed subNed) (r0 := r0) h hl
    refine Keeps.bind (ok_emit _ ⟨rfl, ?_⟩) fun opt _ => Keeps.bind (ok_emit _ ⟨rfl, ?_⟩) fun pes _ =>
      Keeps.bind (ok_monoTryCall _ trivial _ trivial _ trivial _ trivial) fun _ _ => Keeps.pure (OkTriv.triv _ _)
    · rw [← List.cons_append]
      exact (bodyOK_behind hz.1).mpr hb
    · exact (bodyOK_cons (of_eq_true (opOK_callOpR_pes ..))).mpr rfl

theorem ok_callDMR {env : CallEnv} (he : EnvR P env) (h1 : P.s = Rets.one)
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : Ok.ok P rp) (hq : Ok.ok P rq) {p q : Nomm} {b : Bell}
    {key : Option Noun} {goal : CGoalL S} {region : List Nat} :
    Keeps P (InvG P) (Comp.callDMR env rp rq p q b key goal region) := by
  unfold Comp.callDMR
  rw_run
  all_goals first
    | exact he _ _ ‹calleeRets _ _ Option.none = _›
    | exact (Option.some.inj (‹calleeRets _ _ (some _) = _› : some Rets.one = _)).symm

/-- The indirect call. -/
theorem ok_callLR_none {env : CallEnv} (h1 : P.s = Rets.one)
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : Ok.ok P rp) (hq : Ok.ok P rq) {p q : Nomm}
    {goal : CGoalL S} {region : List Nat} :
    Keeps P (InvG P) (Comp.callLR env rp rq p q Option.none goal region Rets.one) := by
  unfold Comp.callLR
  dsimp only
  rw_run
  all_goals exact h1.symm

theorem ok_callLMR {env : CallEnv} (he : EnvR P env) (h1 : P.s = Rets.one) :
    Ok.ok P (@Comp.callLMR S _ Map _ env true) := by
  intro rp hp rq hq p _ q _ info _ goal _ region _
  cases info with
  | none => exact ok_callLR_none (p := p) (q := q) h1 hp hq
  | some x => obtain ⟨b, key, a⟩ := x; exact ok_callDMR he h1 hp hq

theorem ok_runLCHR [HoonMapKeys Map] {env : CallEnv} (he : EnvR P env) (h1 : P.s = Rets.one)
    {snd : Nomm → NeedOrd → Bool} (nm : Nomm) (goal : CGoalL S) (region : List Nat) :
    Keeps P (InvG P) (Comp.runLCHR env snd true nm goal region : CM Map (NextL S)) :=
  ok_runLCX (hint := some (snd, true)) h1.symm (ok_callLMR he h1) nm goal region

/-- **The walk of the model, both modes.** -/
theorem ok_runModel {mono : Bool} {env : CallEnv} (he : EnvR P env) (hm : retsMine mono env = P.s)
    {snd : Nomm → NeedOrd → Bool} (nm : Nomm) (goal : CGoalL LS) (region : List Nat) :
    Keeps P (InvS P) (runModel mono env snd nm goal region) := by
  cases mono with
  | false => exact ok_runLCS2 he hm nm goal region
  | true => exact ok_liftS (ok_runLCHR he hm.symm nm goal region)

end Formalization.SkaModel.RW
