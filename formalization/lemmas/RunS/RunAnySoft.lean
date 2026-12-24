import lemmas.RunS.RunClose

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The laws at `mono` `|` at the slot `AnySoft` (the fortieth Fable run, 2026-12-22)

Since the fortieth run the laws of `+run` at `mono` `|` stand at the slot `EnvIf Ev env.need` (`RunLawA.lean`):
at `Ev := True` they carry (ENV), at `Ev := False` they ask nothing of the soft calls of a state.  Before that
run they stood at `AnySoft`, and laws stated over a law at `AnySoft` (the backward laws of `lemmas/Bwd`) keep
that form.  This file is the bridge: a law at `EnvIf False need` is a law at `AnySoft`, and `closesP_any` is the
closure in the class of the round at `AnySoft`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Lazy

variable {ans : CallAns}
variable {gul : Noun}

/-- A law that asks nothing of the soft calls (`EnvIf False need`) is a law at `AnySoft`. -/
theorem LawA.anySoft {G : GenSf TM → Lazy LS → Prop} {need : Bell → Option NeedOrd}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {sup : Option Nomm} {nm : Nomm} (h : LawA ans gul G (EnvIf False need) run env code sup nm) :
    LawA ans gul G AnySoft run env code sup nm :=
  ⟨fun goal region sa sb nex hr hf _ hok hG hst =>
      ⟨trivial, (h.flat goal region sa sb nex hr hf (EnvIf.any _) hok hG hst).2⟩,
    fun laz th region sa sb nex hr _ hok hG hg hst =>
      ⟨trivial, (h.next laz th region sa sb nex hr (EnvIf.any _) hok hG hg hst).2⟩⟩

/-- **The closure in the class of the round at `AnySoft`**: `closesPA` as it was stated before the fortieth run. -/
theorem closesP_any (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool} {sup : Option Nomm}
    {nm : Nomm} (h : Cls (gul := gul) env snd code false sf sup nm) :
    LawA ans gul (Ents (PieceE env.need)) AnySoft (runLCS2 env snd sup nm) env code sup nm :=
  (closesPA (gul := gul) (Ev := False) env snd code hc hen hsr h).anySoft

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms closesP_any
