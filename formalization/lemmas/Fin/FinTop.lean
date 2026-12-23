import lemmas.Fin.FinStraight
import lemmas.Fin.FinNoLax
import lemmas.Fin.FinLeavesT
import lemmas.Fin.FinSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (FIN) from the leaves (track FIN, 2026-12-17)

The composition of `FinCompose.lean` with the laws that are theorems put in: (BAKE) (`bake_law`) and, where no
shape is pessimized, (STRAIGHT) (`straight_law`), both from `S.doneLeaves`, which since run three is a theorem
(`MemberSteps.doneLeaves_of`) from `S.runLeaves`: three facts of the state behind `+run` and D6.

What is STILL a hypothesis here, beside what RN1's top takes (`CodeOK`, `EnvOK`, `SureRead`, `Cls`, `SoftEmitAt`):
* `fin_of_leaves`: (COERCE) at the states of the compile;
* `fin_of_leaves_pes`: (COERCE); and the two hypotheses on the bell that the ruling of run one keeps (`code b =
  some nm`, `env.need b = some str.need`).  (SOFT), with (STRAIGHT) on the product of `+coerce-soft`, is a theorem
  since run four (`soft_law`, `FinSoft.lean`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **(FIN) at a shape that is not pessimized**, from RN1's top, the leaves of `+run` and (COERCE). -/
theorem fin_of_leaves (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hE : SoftEmitAt (gul := gul) env S.s1 S.nex) :
    FinAt (gul := gul) env.need code b nm str :=
  have D := S.doneLeaves_of hc hen hsr hcl L
  fin_of_steps env snd code b nm hc hen hsr hcl S hCo (bake_law S D) (straight_law S D) hE

/-- **(FIN) at a pessimized shape**, from the same; (SOFT) is a theorem (`soft_law`, `FinSoft.lean`, run four), and
(STRAIGHT) on the product of `+coerce-soft` comes from the four facts that `soft_law` gives. -/
theorem fin_of_leaves_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    FinAt (gul := gul) env.need code b nm str :=
  have D := S.doneLeaves_of hc hen hsr hcl L
  fin_of_steps_pes env snd code b nm hc hen hsr hcl S hCo (bake_law S D)
    (fun nd first g' hcs hts => by
      obtain ⟨hok4, _⟩ := S.ok4 D
      obtain ⟨_, ⟨b4, hb4, _⟩, h0, htgt0, hback, hnd, hlt, hnp⟩ := S.at4 D
      have ho : S.nex.th.there < S.g4.bo := (hok4.lab _ b4 hb4).1
      have ho0 : 0 < S.nex.th.there := by
        cases e : S.nex.th.there with
        | zero => rw [e] at hb4; rw [h0] at hb4; cases hb4
        | succ k => exact Nat.succ_pos k
      obtain ⟨hS, a1, a2, a3, a4⟩ :=
        soft_law hok4 (bakeGo_noLax _ _ _ _ S.bake) hnd hlt hnp ho ho0 htgt0 hback hcs
      exact ⟨hS, straight_law_of hts a1 a2 a3 a4⟩)
    hE hcb hnb

end Formalization.SkaModel.RunSpec
