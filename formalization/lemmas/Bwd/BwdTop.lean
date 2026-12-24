import lemmas.Bwd.BwdRoot
import lemmas.Bwd.BwdArgs

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part fourteen: (BWD) of a function from the backward law of its nomm (track BWD, run one, 2026-12-22)

The pieces of the track in one line each: the per-nomm backward law toward `%done` (`RunBwdLawG`, `BwdSeven.lean`)
gives (RUN-BWD) at the root (`BwdRoot.lean`), which with track FIN's laws of the pieces behind `+run` gives (BWD)
for the exact oracles (`BwdFin.lean`, `BwdMonoFin.lean`), which with (NEED-DET) in its two directions gives (BWD)
for every backward oracle (`BwdHyb.lean`, `BwdArgs.lean`): `FinBwd`, `FinMonoBwd`, the hypotheses of the recursion
`prog_bwd` (`BwdProg.lean`).

* `finBwd_of_blaw`: at a shape that is not pessimized.
* `finBwd_of_blaw_pes`: at a pessimized shape.
* `finMonoBwd_of_blaw`: the code by subject. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **(BWD) of a function by arguments at a shape that is not pessimized**, from the backward law of its nomm
toward the goals without a need, the laws of the pieces at the states of the compile, and (NEED-DET) in its two
directions. -/
theorem finBwd_of_blaw (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hb : RunBwdLawG (gul := gul) AnySoft (runLCS2 env snd Option.none nm) env code Option.none nm)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwd (gul := gul) env.need code b nm str :=
  finBwd_of_exactN (gul := gul) h1 h2
    (finBwdX_of_steps env snd code b nm S (runBwdDone_of_law env snd code nm hb S.nex S.s1 S.run) hCo hBa hSt hE)

/-- **(BWD) of a function by arguments at a pessimized shape**, from the same and (SOFT). -/
theorem finBwd_of_blaw_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hb : RunBwdLawG (gul := gul) AnySoft (runLCS2 env snd Option.none nm) env code Option.none nm)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwd (gul := gul) env.need code b nm str :=
  finBwd_of_exactN (gul := gul) h1 h2
    (finBwdX_of_steps_pes env snd code b nm S (runBwdDone_of_law env snd code nm hb S.nex S.s1 S.run) hCo hBa hSo
      hE hcb hnb)

/-- **(BWD) of the code by subject**, from the backward law of the nomm at `mono` `&` toward the goals without a
need and (NEED-DET) in its two directions. -/
theorem finMonoBwd_of_blaw (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hb : RunBwdLawG (gul := gul) SoftNone (runH env snd Option.none nm) env code Option.none nm)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinMonoBwd (gul := gul) env.need code nm str :=
  finMonoBwd_of_exactN (gul := gul) h1 h2
    (finMonoBwdX_of_run env snd code nm hc hen h
      (fun nex s1 hr => runBwdDoneH_of_law (gul := gul) env snd code nm hc hen hb nex s1 hr))

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms finBwd_of_blaw
open Formalization.SkaModel.RunSpec in
#print axioms finBwd_of_blaw_pes
open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwd_of_blaw
