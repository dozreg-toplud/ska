import proofs.Sound.Run.RunClose

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The closure at the empty code table: the facts of the walk's state under the statics

The walk (`runLCS2 env snd nm`) does not read the code table: `code` enters the closure (`closesPA`,
`proofs/Sound/Run/RunClose.lean`) only through its premises `CodeOK`, `EnvOK`, `SureRead` and as a parameter of the
class `ClsG` that no constructor reads.  The conjuncts of the law that speak of the STATE the walk hands back (`pre`,
`Post`, the class of the need handed back) do not name the table either.  So they hold under the statics alone: the
same closure AT THE EMPTY TABLE `fun _ => none`, where

* `CodeOK`, `SureRead`, `EnvOK.pure` and `EnvOK.sure` are vacuous (each is "for every entry of the table");
* `ClsG` at one table is `ClsG` at every table and at every gate (`ClsG.code_irrel`);
* the fields `sof`, `nolax`, `sofThis`, `surNoLax`, `bell` of `EnvOK` do not name the table (`EnvStat`);
* ONE premise is left, `hsound`: `EnvOK.sound` at the empty table (`snd nom ned = true → SoundAt (fun _ => none)
  nom ned`).  It is a hypothesis of this file.  For the model's `snd` (`sndOf code` of the real table) it is
  the theorem `Drv.sndOf_sound_empty` (`proofs/Sound/Compile/FinEnvFields.lean`), a fact of `+sound-far`.

`closesPA_empty` is the closure itself.
The run equation that this closure also states is about the reference over the empty table and is of no use; the
state conjuncts are what is read (`proofs/Sound/Run/RunS1Static.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {Ev : Prop}
variable {ans : CallAns}
variable {gul : Noun}

/-- **`ClsG` reads neither the code table nor the gate**: no constructor has a premise that names them. -/
theorem ClsG.code_irrel {gul gul' : Noun} {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {code code' : Bell → Option Nomm} {m sf : Bool} {nm : Nomm}
    (h : ClsG gul env snd code m sf nm) : ClsG gul' env snd code' m sf nm := by
  induction h <;>
    first
    | exact ClsG.zero _
    | exact ClsG.one _
    | (apply ClsG.six <;> assumption)
    | (apply ClsG.cons <;> assumption)
    | (apply ClsG.ten <;> assumption)
    | (apply ClsG.twelve <;> assumption)
    | (apply ClsG.three <;> assumption)
    | (apply ClsG.four <;> assumption)
    | (apply ClsG.five <;> assumption)
    | (apply ClsG.seven <;> assumption)
    | (apply ClsG.two <;> assumption)
    | (apply ClsG.direct <;> assumption)
    | (apply ClsG.soft <;> assumption)
    | (apply ClsG.memoSoft <;> assumption)
    | (apply ClsG.memo <;> assumption)
    | (apply ClsG.memoCell <;> assumption)
    | (apply ClsG.mono <;> assumption)
    | (apply ClsG.hintPlain <;> assumption)
    | (apply ClsG.hintSafe <;> assumption)
    | (apply ClsG.hintStat <;> assumption)
    | (apply ClsG.hintDyn <;> assumption)
    | (apply ClsG.hintDrop <;> assumption)
    | (apply ClsG.meanMono <;> assumption)
    | (apply ClsG.meanKonst <;> assumption)
    | (apply ClsG.meanSound <;> assumption)
    | (apply ClsG.meanSoft <;> assumption)

/-- **The static half of `EnvOK`**: the fields that do not name the code table (`sof`, `nolax`, `sofThis`,
`surNoLax`, `bell`; what each says is in the comment of `EnvOK`, `proofs/Sound/Run/RunDirect.lean`).  Since the
soft test of a direct call reads the sock `ka` of the call's info (`+cell-sound`) and not `+sound`, no field
reads the parameter `snd`; it is kept so that the statements that name `EnvStat env snd` stand as they are. -/
structure EnvStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop where
  sof : ∀ ka p q b ned, env.sof ka p q b ned = false →
    cellSound ka ned = true ∨ (needSoft ned (env.sure b) b.less = some false ∧ hinted env.cod p = some false ∧
      hinted env.cod q = some false)
  nolax : ∀ b ned, env.need b = some ned → ordNoLax ned = true
  sofThis : ∀ ka p q b, env.sof ka p q b NeedOrd.this = false
  surNoLax : ∀ b ned, env.need b = some ned → sureNoLax (env.sure b) = true
  bell : ∀ b ned, env.need b = some ned → b.less ≠ Sock.void

/-- `CodeOK` of the empty table. -/
theorem codeOK_empty : CodeOK libT (fun _ => none) := fun _ _ hb => nomatch hb

/-- (SURE-READ) of the empty table. -/
theorem sureRead_empty (env : CallEnv) : SureRead (gul := gul) env (fun _ => none) := fun _ _ hb => nomatch hb

/-- **`EnvOK` at the empty table** from the static half and (SOUND) at the empty table: (PURE) and (SURE) speak of
the entries of the table. -/
theorem EnvStat.empty {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (h : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) :
    EnvOK (gul := gul) env snd (fun _ => none) where
  pure := fun _ _ _ hb => nomatch hb
  sound := hsound
  sure := fun _ _ _ _ _ hb => nomatch hb
  sof := h.sof
  nolax := h.nolax
  sofThis := h.sofThis
  surNoLax := h.surNoLax
  bell := h.bell
  rets := fun _ _ _ _ hb => nomatch hb

/-- **The closure at the empty table**, `mono` `|`: `LawA` of every nomm of the class of ANY table, under the
statics and `hsound`.  Its conjuncts about the state (`pre`, `Post`, the class of the need handed back) are facts
of the walk under the statics. -/
theorem closesPA_empty {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {sf : Bool} {nm : Nomm} (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    (hcl : Cls (gul := gul) env snd code false sf nm) :
    LawA ans gul (Ents (PieceE env.need)) (EnvIf Ev env.need env.mine) (runLCS2 env snd nm) env (fun _ => none) nm
      env.mine :=
  closesPA (gul := gul) env snd (fun _ => none) codeOK_empty (hst.empty hsound) (sureRead_empty env)
    (ClsG.code_irrel hcl)

end Formalization.SkaModel.RunSpec
