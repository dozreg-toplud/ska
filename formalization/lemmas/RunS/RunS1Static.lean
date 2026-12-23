import lemmas.RunS.RunEmptyTable
import lemmas.Fin.FinSoftPre

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `S1All` under the statics (route J2)

Track RN1, run forty-one, 2026-12-23.  `S1All need s1 nex` (track FIN, `lemmas/Fin/FinSoftPre.lean`) is everything
the fold over `+coerce-lazy` takes of the state behind `+run`: thirteen fields, each a theorem of `+run` that is read
off the closure (`closesPA`) and so took `CodeOK`, `EnvOK`, `SureRead` beside the class.  None of the thirteen names
the code table or a run, and the walk does not read the table.  Here: `S1All` under THE STATICS, by `s1All_of_cls`
at the empty table (`lemmas/RunS/RunEmptyTable.lean`):

* `hst : EnvStat env snd`, the five fields of `EnvOK` that do not name the table;
* `hcl`, the class of the nomm at any table (`ClsG` does not read it);
* `hsound`, (SOUND) at the empty table: THE ONE HYPOTHESIS, a fact of `+sound-far` owed by track FIN for the
  model's `snd`.

This leaf imports `lemmas/Fin` and is NOT imported by `lemmas/RunS/All.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {gul : Noun}

/-- **`S1All` under the statics**: every one of the thirteen facts of the state behind `+run`, with no premise on
the code table but (SOUND) of `snd` at the empty one. -/
theorem s1All_static {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env snd)
    (hsound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) (fun _ => none) nom ned) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    S1All env.need s1 nex :=
  s1All_of_cls (gul := gul) (code := fun _ => none) codeOK_empty (hst.empty hsound) (sureRead_empty env)
    (ClsG.code_irrel hcl) hrun

#print axioms Formalization.SkaModel.RunSpec.s1All_static

end Formalization.SkaModel.RunSpec
