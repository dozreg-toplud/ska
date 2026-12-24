import lemmas.Bwd.BwdFin
import lemmas.Fin.FinMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part ten: the code by subject (track BWD, run one, 2026-12-22)

The twin of `fin_mono` (`Fin/FinMono.lean`): the steps between the straight of `+compile-unary` and the open code
of the state after `+run` at `mono` `&` ((STRAIGHT), the law of `+kerf`, the request against the store) relate a
run of the code to a run of the code, so they pass the converse as they are.  They are FIN's `fin_mono_open`
(`fin_mono` up to its last step, split off for this track on 2026-12-22; run one had copied its 90 lines), with
(RUN-BWD) at the root in the place of RN1's top.

* `RunBwdDoneH`: **(RUN-BWD) at the root, `mono` `&`** (a NAMED PREMISE, not proved).
* `finMonoBwdX_of_run`: (BWD) of the code by subject for the exact oracles, from it. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy
variable {σ : Type}
variable {gul : Noun}

/-- **(RUN-BWD) at the root call of `+run`, `mono` `&`** (a NAMED PREMISE): `s1` is the state after `+run` of `nm`
toward `%done` at `mono` `&` and `nex` what it hands back.  For an exact oracle and a subject that the annotation
fits: when the code of `s1`, from `nex.th` under the requests of the need about the subject, returns, the
reference returns. -/
def RunBwdDoneH (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX (gul := gul) O code env.need → Fits (gul := gul) code nm subj →
    (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) of the code by subject for the exact oracles**, from (RUN-BWD) at the root, the law of `+kerf` and
(STRAIGHT). -/
theorem finMonoBwdX_of_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hR : ∀ nex s1, runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      RunBwdDoneH (gul := gul) env code nm s1 nex) :
    FinMonoBwdX (gul := gul) env.need code nm str := by
  obtain ⟨nex, s1, hr, _, _, hE⟩ := fin_mono_open (gul := gul) env snd code nm hc hen h
  intro σ O st trace subj hO hF hrun0
  refine hR nex s1 hr O st trace subj hO hF ?_
  rw [← hE O st trace subj, Option.isSome_map]; exact hrun0

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwdX_of_run
