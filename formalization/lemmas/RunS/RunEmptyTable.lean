import lemmas.RunS.RunClose

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The closure at the empty code table: the facts of the walk's state under the statics

Track RN1, run forty-one, 2026-12-23 (route J2, ruled by the coordinator).  The walk (`runLCS2 env snd sup nm`) does
not read the code table: `code` enters the closure (`closesPA`, `lemmas/RunS/RunClose.lean`) only through its
premises `CodeOK`, `EnvOK`, `SureRead` and as a parameter of the class `ClsG` that no constructor reads.  The
conjuncts of the law that speak of the STATE the walk hands back (`pre`, `Post`, the class of the need handed
back) do not name the table either.  So they hold under the statics alone: the same closure AT THE EMPTY TABLE
`fun _ => none`, where

* `CodeOK`, `SureRead`, `EnvOK.pure` and `EnvOK.sure` are vacuous (each is "for every entry of the table");
* `ClsG` at one table is `ClsG` at every table and at every gate (`ClsG.code_irrel`);
* the fields `sof`, `nolax`, `sofThis`, `surNoLax`, `bell` of `EnvOK` do not name the table (`EnvStat`);
* ONE premise is left, `hsound`: `EnvOK.sound` at the empty table (`snd nom ned = true → SoundAt (fun _ => none)
  nom ned`).  For the model's `snd` (`sndOf code` of the real table) it is a fact of `+sound-far` that track FIN
  owes (the two-table form of `sfAt_sound`, `lemmas/Fin/FinEnvC.lean`); it is a HYPOTHESIS here.

`closure_empty` gives the four premises of `closesPA` at the empty table; `closesPA_empty` is the closure itself.
The run equation that this closure also states is about the reference over the empty table and is of no use; the
state conjuncts are what is read (`lemmas/RunS/RunS1Static.lean`).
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
    {code code' : Bell → Option Nomm} {m sf : Bool} {sup : Option Nomm} {nm : Nomm}
    (h : ClsG gul env snd code m sf sup nm) : ClsG gul' env snd code' m sf sup nm := by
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
`surNoLax`, `bell`; their Hoon lines are in the comment of `EnvOK`, `lemmas/RunS/RunDirect.lean`). -/
structure EnvStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop where
  sof : ∀ nom p q b ned, env.sof nom p q b ned = false →
    snd nom ned = true ∨ (needSoft ned (env.sure b) b.less = some false ∧ hinted env.cod p = some false ∧
      hinted env.cod q = some false)
  nolax : ∀ b ned, env.need b = some ned → ordNoLax ned = true
  sofThis : ∀ nom p q b, env.sof nom p q b NeedOrd.this = false
  surNoLax : ∀ b ned, env.need b = some ned → sureNoLax (env.sure b) = true
  bell : ∀ b ned, env.need b = some ned → b.less ≠ Sock.void

/-- `EnvOK` at any table has the static half. -/
theorem EnvOK.stat {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (h : EnvOK (gul := gul) env snd code) : EnvStat env snd :=
  ⟨h.sof, h.nolax, h.sofThis, h.surNoLax, h.bell⟩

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

/-- **The four premises of `closesPA` at the empty table**, from the statics, the class at any table and
`hsound`. -/
theorem closure_empty {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {m sf : Bool}
    {sup : Option Nomm} {nm : Nomm} (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    (hcl : Cls (gul := gul) env snd code m sf sup nm) :
    CodeOK libT (fun _ => none) ∧ EnvOK (gul := gul) env snd (fun _ => none) ∧
      SureRead (gul := gul) env (fun _ => none) ∧ Cls (gul := gul) env snd (fun _ => none) m sf sup nm :=
  ⟨codeOK_empty, hst.empty hsound, sureRead_empty env, ClsG.code_irrel hcl⟩

/-- **The closure at the empty table**, `mono` `|`: `LawA` of every nomm of the class of ANY table, under the
statics and `hsound`.  Its conjuncts about the state (`pre`, `Post`, the class of the need handed back) are facts
of the walk under the statics. -/
theorem closesPA_empty {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {sf : Bool}
    {sup : Option Nomm} {nm : Nomm} (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned)
    (hcl : Cls (gul := gul) env snd code false sf sup nm) :
    LawA ans gul (Ents (PieceE env.need)) (EnvIf Ev env.need) (runLCS2 env snd sup nm) env (fun _ => none) sup nm :=
  closesPA (gul := gul) env snd (fun _ => none) codeOK_empty (hst.empty hsound) (sureRead_empty env)
    (ClsG.code_irrel hcl)

#print axioms Formalization.SkaModel.RunSpec.ClsG.code_irrel
#print axioms Formalization.SkaModel.RunSpec.closure_empty
#print axioms Formalization.SkaModel.RunSpec.closesPA_empty

end Formalization.SkaModel.RunSpec
