import lemmas.Bwd.BwdLift
import lemmas.Bwd.BwdBridge
import lemmas.Bwd.BwdMonoFin
import lemmas.Bwd.BwdArgs

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), the lift of route (B), part two: the converse of a straight at every scry gate (track BWD, run four)

`BwdLift.lean` proves the converse at a run that the forward law over answers describes at every library
(`ret_of_totL`).  Here it is carried up to (BWD) of a straight, in `L` forms that stand BESIDE the forms at the
gate `A 0` (`runBwdDone_of_abs`, `finBwd_of_abs`, `finBwd_of_cls`, .. of `BwdAbs.lean`, `BwdBridge.lean`), which
stay as they are.

What an `L` form takes that the old form does not.  The argument runs the forward law at the libraries
`totL k lib` (the scry call made total with a fake answer), so every hypothesis that the forward law is derived
from is taken AT EVERY LIBRARY, as a plain `∀ lib' : Lib` (the ruling of the coordinator, 2026-12-23):

* the law itself (`RunDoneO`, `RunEqO`), law 5.7 (`SoftEmitAt`), and above them `CodeOK`, `EnvOK`, `SureRead`;
* **the subject's `Fits`**: `Fits code nm subj` is not monotone in the library (`Annot lib` reads `Mink lib` on
  both sides of an implication), so the `L` forms of (BWD) take `FitsL code nm subj`, the subject's `Fits` at
  every library.  At the top it comes from `∀ lib', CodeOK lib' code`.

The three total facts of the analysis ((PURE-T), (SURE-T), (SURE-READ-T)), the laws of the pieces ((COERCE),
(BAKE), (SOFT), (STRAIGHT)) and (NEED-DET) are taken at the section's library only.

* `FitsL`, `RunBwdDoneL`, `RunBwdDoneHL`, `FinBwdXL`, `FinMonoBwdXL`, `FinBwdL`, `FinMonoBwdL`: the definitions
  of `BwdFin.lean`, `BwdMonoFin.lean`, `BwdDef.lean` with `FitsL` in the place of `Fits`.
* `runBwdDoneL_of_abs`, `runBwdDoneHL_of_abs`: (RUN-BWD) at the root from the abstract law at every library.
* `bwd_tailL`, `finBwdXL_of_steps`, `finBwdXL_of_steps_pes`, `finMonoBwdXL_of_run`, `finBwdL_of_exact`,
  `finMonoBwdL_of_exact`: the steps of `BwdFin.lean`, `BwdMonoFin.lean`, `BwdHyb.lean`; `Fits` only passes
  through them, so the proofs are the same.
* `finBwdL_of_abs`, `finBwdL_of_abs_pes`, `finMonoBwdL_of_abs`: (BWD) of a straight by route (B), every gate.
* `finBwdL_of_cls`, `finBwdL_of_cls_pes`, `finMonoBwdL_of_all`: the same from the roots of the walk over answers.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The definitions -/

/-- **The subject fits at every library**: `Fits code nm subj` (what (RUN) takes of the subject) at every
library. -/
def FitsL (code : Bell → Option Nomm) (nm : Nomm) (subj : Noun) (gul : Noun := A 0) : Prop :=
  ∀ lib' : Lib, @Fits lib' ⟨⟩ code nm subj gul

/-- At the section's library. -/
theorem FitsL.here {code : Bell → Option Nomm} {nm : Nomm} {subj : Noun} (h : FitsL (gul := gul) code nm subj) :
    Fits (gul := gul) code nm subj := h libS

/-- `RunBwdDone` (`BwdFin.lean`) for a subject that fits at every library. -/
def RunBwdDoneL (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (f : Form),
    OracleX (gul := gul) O code env.need → FitsL (gul := gul) code nm subj →
    Closes (World.enter O st trace) s1 (about subj nex.th.there nex.laz f) = true →
    SoftEmit (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f) →
    (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- `RunBwdDoneH` (`BwdMonoFin.lean`) for a subject that fits at every library. -/
def RunBwdDoneHL (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX (gul := gul) O code env.need → FitsL (gul := gul) code nm subj →
    (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- `FinBwdX` (`BwdDef.lean`) for a subject that fits at every library. -/
def FinBwdXL (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
    OracleX (gul := gul) O code need → FitsL (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    (execEntry libT O st str vals trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- `FinMonoBwdX` (`BwdDef.lean`) for a subject that fits at every library. -/
def FinMonoBwdXL (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX (gul := gul) O code need → FitsL (gul := gul) code nm subj →
    (execEntry libT O st str [subj] trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) of a straight by arguments, at every scry gate**: `FinBwd` (`BwdDef.lean`) for a subject that fits at
every library. -/
def FinBwdL (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
    OracleBwd (gul := gul) O code need → TraceBlind O → FitsL (gul := gul) code nm subj →
    SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    (execEntry libT O st str vals trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) at `mono` `&`, at every scry gate**: `FinMonoBwd` (`BwdDef.lean`) for a subject that fits at every
library. -/
def FinMonoBwdL (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleBwd (gul := gul) O code need → TraceBlind O → FitsL (gul := gul) code nm subj →
    (execEntry libT O st str [subj] trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- The old form gives the `L` form (a subject that fits at every library fits at this one). -/
theorem FinBwd.toL {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwd (gul := gul) need code b nm str) : FinBwdL (gul := gul) need code b nm str :=
  fun O st trace subj vals hO hT hF hB hsp hrun => h O st trace subj vals hO hT hF.here hB hsp hrun

/-- The old form gives the `L` form, `mono` `&`. -/
theorem FinMonoBwd.toL {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwd (gul := gul) need code nm str) :
    FinMonoBwdL (gul := gul) need code nm str :=
  fun O st trace subj hO hT hF hrun => h O st trace subj hO hT hF.here hrun

/-! ## 2. (RUN-BWD) at the root, every gate -/

/-- **(RUN-BWD) at the root from the abstract forward law at every library** (route (B) at every scry gate),
`mono` `|`: the run of the closed code grows with the library (`Run_lib_mono`) and with the oracle (`Run_mono`),
and the law at the library `lib'` describes it there. -/
theorem runBwdDoneL_of_abs (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM)
    (nex : NextL LS) (hL : ∀ lib' : Lib, @RunDoneO lib' ⟨⟩ env code nm s1 nex gul)
    (hE : ∀ lib' : Lib, @SoftEmitAt lib' ⟨⟩ env s1 nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b)) :
    RunBwdDoneL (gul := gul) env code nm s1 nex := by
  intro σ O st trace subj f hO hF hC1 _ hrun
  exact ret_of_totL env code nm trace subj
    (fun lib' O' => @Run lib' ⟨⟩ σ (World.enter O' st trace) s1 nex.th (about subj nex.th.there nex.laz f) gul) hO
    (fun lib' O' a hl hle ha =>
      Run_lib_mono hl _ _ _ _ gul a (Run_mono (gul := gul) hle st trace s1 nex.th _ a ha))
    (fun lib' O' ask mk0 hA hOO hs =>
      hL lib' O' st trace subj ask mk0 f hA hOO (hF lib') hs hC1 (hE lib' _ subj f))
    hpT hsT hrT hrun

/-- **(RUN-BWD) at the root from the abstract forward law at every library**, `mono` `&`. -/
theorem runBwdDoneHL_of_abs (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM)
    (nex : NextL LS) (hL : ∀ lib' : Lib, @RunDoneOH lib' ⟨⟩ env code nm s1 nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b)) :
    RunBwdDoneHL (gul := gul) env code nm s1 nex := by
  intro σ O st trace subj hO hF hrun
  exact ret_of_totL env code nm trace subj
    (fun lib' O' => @Run lib' ⟨⟩ σ (World.enter O' st trace) s1 nex.th (about subj nex.th.there nex.laz whole) gul)
    hO
    (fun lib' O' a hl hle ha =>
      Run_lib_mono hl _ _ _ _ gul a (Run_mono (gul := gul) hle st trace s1 nex.th _ a ha))
    (fun lib' O' ask mk0 hA hOO hs => hL lib' O' st trace subj ask mk0 hA hOO (hF lib') hs)
    hpT hsT hrT hrun

/-! ## 3. The steps of `BwdFin.lean`, `BwdMonoFin.lean`, `BwdHyb.lean` (the subject's `Fits` passes through) -/

/-- `bwd_tail` for a subject that fits at every library. -/
theorem bwd_tailL (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str)
    (hR : RunBwdDoneL (gul := gul) env code nm S.s1 S.nex)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mB : Regs)
    (hO : OracleX (gul := gul) O code env.need) (hF : FitsL (gul := gul) code nm subj)
    (hB : SkaModel.Fits b.less subj)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB)
    (hrun : (runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  obtain ⟨mF, hmF, hbk⟩ := hBa O st trace gul subj mB hB hmB
  obtain ⟨hC1, hco⟩ := hCo (by rw [S.done]; rfl) O st trace subj mF whole hB hmF
  rw [hbk] at hrun
  have h3 : (Run (gul := gul) ⟨O, st, mF, [], trace⟩ S.s3 (jmp0 S.nex.th.there) []).isSome = true := by
    rw [run_closed O st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done, Option.isSome_map]
    exact hrun
  have h1 : (Run (gul := gul) (World.enter O st trace) S.s1 S.nex.th
      (about subj S.nex.th.there S.nex.laz whole)).isSome = true := by
    rw [← blur_isSome hco]; exact h3
  exact hR O st trace subj whole hO hF hC1 (hE _ subj whole) h1

/-- `finBwdX_of_steps` for a subject that fits at every library. -/
theorem finBwdXL_of_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hR : RunBwdDoneL (gul := gul) env code nm S.s1 S.nex)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex) :
    FinBwdXL (gul := gul) env.need code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  obtain ⟨hneed, hrunS⟩ := hSt
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB] at hrun
  exact bwd_tailL (gul := gul) env snd code b nm S hR hCo hBa hE O st trace subj mB hO hF hB hmB hrun

/-- `finBwdX_of_steps_pes` for a subject that fits at every library. -/
theorem finBwdXL_of_steps_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hR : RunBwdDoneL (gul := gul) env code nm S.s1 S.nex)
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt (gul := gul) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    FinBwdXL (gul := gul) env.need code b nm str := by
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
      exact bwd_tailL (gul := gul) env snd code b nm S hR hCo hBa hE O st trace subj mB hO hF hB hfb hrun
    | none =>
      rw [hfb] at hS
      obtain ⟨x, hx, hrun'⟩ := hS
      rw [hrun'] at hrun
      cases ha : O.call st b true [x] trace gul with
      | none => rw [ha] at hrun; cases hrun
      | some a =>
        obtain ⟨m, r, hr, -⟩ := hO.bwd.soft st b nm str.need subj x trace a hcb hnb hB (hneed ▸ hx) ha
        exact ⟨m, by rw [hr]; rfl⟩

/-- `finMonoBwdX_of_run` for a subject that fits at every library. -/
theorem finMonoBwdXL_of_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hR : ∀ nex s1, runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      RunBwdDoneHL (gul := gul) env code nm s1 nex) :
    FinMonoBwdXL (gul := gul) env.need code nm str := by
  obtain ⟨nex, s1, hr, _, _, hE⟩ := fin_mono_open (gul := gul) env snd code nm hc hen h
  intro σ O st trace subj hO hF hrun0
  refine hR nex s1 hr O st trace subj hO hF ?_
  rw [← hE O st trace subj, Option.isSome_map]; exact hrun0

/-- `finBwd_of_exact` (with `ArgsDet` derived) for a subject that fits at every library. -/
theorem finBwdL_of_exact {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : FinBwdXL (gul := gul) need code b nm str) : FinBwdL (gul := gul) need code b nm str := by
  intro σ O st trace subj vals hO hT hf hx hv hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have ha' := execEntry_mono (hybL_le (gul := gul) code need O) str st vals trace gul a ha
  exact h (hybL (gul := gul) code need O) st trace subj vals
    (hybL_exact hO hT hdet hdetT (argsDet_of_needDet hdet hdetT)) hf hx hv (by rw [ha']; rfl)

/-- `finMonoBwd_of_exact` (with `ArgsDet` derived) for a subject that fits at every library. -/
theorem finMonoBwdL_of_exact {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : FinMonoBwdXL (gul := gul) need code nm str) : FinMonoBwdL (gul := gul) need code nm str := by
  intro σ O st trace subj hO hT hf hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have ha' := execEntry_mono (hybL_le (gul := gul) code need O) str st [subj] trace gul a ha
  exact h (hybL (gul := gul) code need O) st trace subj
    (hybL_exact hO hT hdet hdetT (argsDet_of_needDet hdet hdetT)) hf (by rw [ha']; rfl)

/-! ## 4. (BWD) of a straight by route (B), every gate -/

/-- **(BWD) of a function by arguments at a shape that is not pessimized, by route (B), at every scry gate**:
from the abstract forward law at the root call of `+run` and law 5.7 at every library, the three total facts,
the laws of the pieces at the states of the compile, and (NEED-DET) in its two directions. -/
theorem finBwdL_of_abs (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : ∀ lib' : Lib, @SoftEmitAt lib' ⟨⟩ env S.s1 S.nex gul)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm str :=
  finBwdL_of_exact h1 h2
    (finBwdXL_of_steps env snd code b nm S
      (runBwdDoneL_of_abs env code nm S.s1 S.nex
        (fun lib' => @runDoneO_of_runEqO lib' ⟨⟩ gul env code nm S.s1 S.nex (hL lib')) hE hpT hsT hrT)
      hCo hBa hSt (hE libS))

/-- **(BWD) of a function by arguments at a pessimized shape, by route (B), at every scry gate.** -/
theorem finBwdL_of_abs_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : ∀ lib' : Lib, @SoftEmitAt lib' ⟨⟩ env S.s1 S.nex gul)
    (hcb : code b = some nm) (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm str :=
  finBwdL_of_exact h1 h2
    (finBwdXL_of_steps_pes env snd code b nm S
      (runBwdDoneL_of_abs env code nm S.s1 S.nex
        (fun lib' => @runDoneO_of_runEqO lib' ⟨⟩ gul env code nm S.s1 S.nex (hL lib')) hE hpT hsT hrT)
      hCo hBa hSo (hE libS) hcb hnb)

/-- **(BWD) of the code by subject, by route (B), at every scry gate.** -/
theorem finMonoBwdL_of_abs (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    {str : Straight TM} (h : unaryDone env snd nm = some str)
    (hL : ∀ (lib' : Lib) nex s1,
      runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      @RunEqO lib' ⟨⟩ env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinMonoBwdL (gul := gul) env.need code nm str :=
  finMonoBwdL_of_exact h1 h2
    (finMonoBwdXL_of_run env snd code nm (hc libS) (hen libS) h
      (fun nex s1 hr => runBwdDoneHL_of_abs env code nm s1 nex
        (fun lib' => @runDoneOH_of_runEqO lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') s1 nex hr
          (hL lib' nex s1 hr))
        hpT hsT hrT))

/-! ## 5. From the roots of the walk over answers, every gate -/

/-- **(BWD) of a function by arguments at a shape that is not pessimized, from the closure of the walk over
answers, at every scry gate.**  `CodeOK`, `EnvOK`, `SureRead` and law 5.7 are taken at every library. -/
theorem finBwdL_of_cls (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : ∀ lib' : Lib, @SoftEmitAt lib' ⟨⟩ env S.s1 S.nex gul)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm str :=
  finBwdL_of_abs env snd code b nm S
    (fun lib' => @runEqO_of_runEqA lib' ⟨⟩ gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex
      (@runEqA_root lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') (hsr lib') sf hcl S.nex S.s1 S.run))
    hpT hsT hrT hCo hBa hSt hE h1 h2

/-- **(BWD) of a function by arguments at a pessimized shape, from the closure of the walk over answers, at
every scry gate.** -/
theorem finBwdL_of_cls_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : CoerceLaw (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : ∀ lib' : Lib, @SoftEmitAt lib' ⟨⟩ env S.s1 S.nex gul)
    (hcb : code b = some nm) (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm str :=
  finBwdL_of_abs_pes env snd code b nm S
    (fun lib' => @runEqO_of_runEqA lib' ⟨⟩ gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex
      (@runEqA_root lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') (hsr lib') sf hcl S.nex S.s1 S.run))
    hpT hsT hrT hCo hBa hSo hE hcb hnb h1 h2

/-- **(BWD) of the code by subject, from the closure of the walk over answers at `mono` `&`, at every scry
gate.** -/
theorem finMonoBwdL_of_all (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    {str : Straight TM} (h : unaryDone env snd nm = some str)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinMonoBwdL (gul := gul) env.need code nm str :=
  finMonoBwdL_of_abs env snd code nm hc hen h
    (fun lib' nex s1 hr => @runEqO_of_runEqA lib' ⟨⟩ gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0)
      s1 nex (@runEqA_rootH lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') nex s1 hr))
    hpT hsT hrT h1 h2

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms runBwdDoneL_of_abs
open Formalization.SkaModel.RunSpec in
#print axioms finBwdL_of_abs
open Formalization.SkaModel.RunSpec in
#print axioms finBwdL_of_cls
open Formalization.SkaModel.RunSpec in
#print axioms finBwdL_of_cls_pes
open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwdL_of_all
