import lemmas.Fin.FinStraight
import lemmas.Fin.FinNoLax
import lemmas.Fin.FinLeavesT

/-! # (FIN) from the leaves (track FIN, 2026-12-17)

The composition of `FinCompose.lean` with the laws that are theorems put in: (BAKE) (`bake_law`) and, where no
shape is pessimized, (STRAIGHT) (`straight_law`), both from `S.doneLeaves`, which since run three is a theorem
(`MemberSteps.doneLeaves_of`) from `S.runLeaves`: three facts of the state behind `+run` and D6.

What is STILL a hypothesis here, beside what RN1's top takes (`CodeOK`, `EnvOK`, `SureRead`, `Cls`, `SoftEmitAt`):
* `fin_of_leaves`: (COERCE) at the states of the compile;
* `fin_of_leaves_pes`: (COERCE), and (SOFT) with (STRAIGHT) on the product of `+coerce-soft`; and the two
  hypotheses on the bell that the ruling of run one keeps (`code b = some nm`, `env.need b = some str.need`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(FIN) at a shape that is not pessimized**, from RN1's top, the leaves of `+run` and (COERCE). -/
theorem fin_of_leaves (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hCo : CoerceLaw b.less S.s1 S.nex S.nedF S.s3) (hE : SoftEmitAt env S.s1 S.nex) :
    Fin env code b nm str :=
  have D := S.doneLeaves_of hc hen hsr hcl L
  fin_of_steps env snd code b nm hc hen hsr hcl S hCo (bake_law S D) (straight_law S D) hE

/-- **(FIN) at a pessimized shape**, from the same and (SOFT). -/
theorem fin_of_leaves_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hCo : CoerceLaw b.less S.s1 S.nex S.nedF S.s3)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    Fin env code b nm str :=
  fin_of_steps_pes env snd code b nm hc hen hsr hcl S hCo (bake_law S (S.doneLeaves_of hc hen hsr hcl L)) hSo hE hcb
    hnb

end Formalization.SkaModel.RunSpec
