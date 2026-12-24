import lemmas.Bwd.BwdHyb
import lemmas.Fin.FinCompose

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part nine: from (BWD) at the root call of `+run` to (BWD) of the function (track BWD, run one, 2026-12-22)

Track FIN composes (FIN) at a function from RN1's top and the laws of the pieces behind `+run` (`fin_of_steps`,
`fin_of_steps_pes`, `Fin/FinCompose.lean`).  The laws of the pieces, (STRAIGHT), (BAKE), (COERCE), (SOFT), relate
a run of the code to a run of the code: they do not read the reference, so they pass the converse as they are.
Only RN1's top reads the reference.  Hence (BWD) of a function, for the exact oracles, comes from ONE statement
about `+run`:

* `RunBwdDone`: **(RUN-BWD) at the root** (a NAMED PREMISE, not proved): when the closed code of the state after
  `+run` toward `%done`, run from the jump handed back under the requests of the need about the subject, returns,
  the reference returns on the subject.  The twin of `run_done_enter` (`cls_lawRUNP_closed_done`).
* `bwd_tail`, `finBwdX_of_steps`, `finBwdX_of_steps_pes`: (BWD) for the exact oracles at a shape that is not
  pessimized and at a pessimized one.  At a pessimized shape the fall (the bell called by subject on a rebuilt
  subject) returns in the reference on the subject of the run by the clause `soft` of the backward oracle.

With `finBwd_of_exact` (`BwdHyb.lean`) this is `FinBwd`, the hypothesis of the recursion `prog_bwd`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **(RUN-BWD) at the root call of `+run`** (a NAMED PREMISE): `s1` is the state after `+run` of `nm` toward
`%done` and `nex` what it hands back.  For an exact oracle and a subject that the annotation fits: when the closed
code of `s1`, from `nex.th` under the requests of the need about the subject, returns, the reference returns. -/
def RunBwdDone (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (f : Form),
    OracleX (gul := gul) O code env.need → Fits (gul := gul) code nm subj →
    Closes (World.enter O st trace) s1 (about subj nex.th.there nex.laz f) = true →
    SoftEmit (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f) →
    (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **From the block code after the load of the baked registers back to Nock**: (BAKE), (COERCE) and (RUN-BWD) at
the root. -/
theorem bwd_tail (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str)
    (hR : RunBwdDone (gul := gul) env code nm S.s1 S.nex)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mB : Regs)
    (hO : OracleX (gul := gul) O code env.need) (hF : Fits (gul := gul) code nm subj) (hB : SkaModel.Fits b.less subj)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB)
    (hrun : (runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  obtain ⟨mF, hmF, hbk⟩ := hBa O st trace gul subj mB hB hmB
  obtain ⟨hC1, hco⟩ := hCo (by rw [S.done]; rfl) O st trace subj mF whole hB hmF
  rw [hbk] at hrun
  have h3 : (Run (gul := gul) ⟨O, st, mF, [], trace⟩ S.s3 (jmp0 S.nex.th.there) []).isSome = true := by
    rw [run_closed O st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done, Option.isSome_map]
    exact hrun
  have h1 : (Run (gul := gul) (World.enter O st trace) S.s1 S.nex.th (about subj S.nex.th.there S.nex.laz whole)).isSome
      = true := by
    rw [← blur_isSome hco]; exact h3
  exact hR O st trace subj whole hO hF hC1 (hE _ subj whole) h1

/-- **(BWD) for the exact oracles at a shape that is not pessimized**, from (RUN-BWD) at the root and the laws of
the pieces at the states of the compile. -/
theorem finBwdX_of_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hR : RunBwdDone (gul := gul) env code nm S.s1 S.nex)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex) :
    FinBwdX (gul := gul) env.need code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  obtain ⟨hneed, hrunS⟩ := hSt
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB] at hrun
  exact bwd_tail (gul := gul) env snd code b nm S hR hCo hBa hE O st trace subj mB hO hF hB hmB hrun

/-- **(BWD) for the exact oracles at a pessimized shape**, from the same and (SOFT).  When the subject lacks a part
of the entry need the code is the fall, the bell itself called by subject on a rebuilt subject: the backward
oracle says that the reference returns on the subject of the run (clause `soft`). -/
theorem finBwdX_of_steps_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hR : RunBwdDone (gul := gul) env code nm S.s1 S.nex)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    FinBwdX (gul := gul) env.need code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  have hfin := S.fin
  simp only [Option.map_some, finPes] at hfin
  cases hcs : coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 with
  | none => rw [hcs] at hfin; cases hfin
  | some x =>
    obtain ⟨⟨nd, first⟩, g'⟩ := x
    rw [hcs] at hfin
    simp only [Option.bind_some] at hfin
    obtain ⟨hSoft, hneed, hrunS⟩ := hSo nd first g' hcs hfin
    have hsp' := hsp
    rw [hneed] at hsp'
    obtain ⟨m', hm'⟩ := fill_of_split whole nd subj vals HoonMap.empty hsp'
    rw [hrunS O st trace gul subj vals m' hsp' hm'] at hrun
    have hS := hSoft O st trace gul subj m' hB hm'
    cases hfb : fillNeed whole S.bak.1 subj HoonMap.empty with
    | some mB =>
      rw [hfb] at hS
      rw [hS] at hrun
      exact bwd_tail (gul := gul) env snd code b nm S hR hCo hBa hE O st trace subj mB hO hF hB hfb hrun
    | none =>
      rw [hfb] at hS
      obtain ⟨x, hx, hrun'⟩ := hS
      rw [hrun'] at hrun
      cases ha : O.call st b true [x] trace gul with
      | none => rw [ha] at hrun; cases hrun
      | some a =>
        obtain ⟨m, r, hr, -⟩ := hO.bwd.soft st b nm str.need subj x trace a hcb hnb hB (hneed ▸ hx) ha
        exact ⟨m, by rw [hr]; rfl⟩

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms finBwdX_of_steps
open Formalization.SkaModel.RunSpec in
#print axioms finBwdX_of_steps_pes
