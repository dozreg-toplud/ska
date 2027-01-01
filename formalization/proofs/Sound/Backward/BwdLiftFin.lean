import proofs.Sound.Backward.BwdLift
import proofs.Sound.Backward.BwdBridge
import proofs.Sound.Backward.BwdHyb
import proofs.Sound.Compile.FinCompose
import proofs.Sound.Compile.FinMono
import proofs.Sound.Backward.BwdArgs

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), the lift of route (B): the converse of a straight at every scry gate

`BwdLift.lean` proves the converse at a run that the forward law over answers describes at every library
(`ret_of_totL`).  Here it is carried up to (BWD) of a straight, in `L` forms.

What an `L` form takes that a form at the gate `A 0` would not.  The argument runs the forward law at the libraries `totL k lib`
(the scry call made total with a fake answer), so every hypothesis that the forward law is derived from is taken AT
EVERY LIBRARY, as a plain `∀ lib' : Lib`:

* the law itself, law 5.7 (the law of `+soft-emit`), and above them `CodeOK`, `EnvOK`, `SureRead`;
* **the subject's `Fits`**: `Fits code nm subj` is not monotone in the library (`Annot lib` reads `Mink lib` on
  both sides of an implication), so the `L` forms of (BWD) take `FitsL code nm subj`, the subject's `Fits` at
  every library.  At the top it comes from `∀ lib', CodeOK lib' code`.

The three total facts of the analysis ((PURE-T), (SURE-T), (SURE-READ-T)), the laws of the pieces ((COERCE),
(BAKE), (SOFT), (STRAIGHT)) and (NEED-DET) are taken at the section's library only.

* `FitsL`, `RunBwdDoneHL`, `FinBwdXL`, `FinMonoBwdXL`, `FinBwdL`, `FinMonoBwdL`: the statements
  of (BWD).  The forms with an `X` in the name take an exact oracle (`OracleX`), the others an oracle that is
  backward (`OracleBwd`) and does not read the content of mean frames (`TraceBlind`).
* `runBwdDoneHL_of_abs`: (RUN-BWD) at the root from the abstract law at every library.
* `finMonoBwdXL_of_run`, `finBwdL_of_exact`,
  `finMonoBwdL_of_exact`: the steps from the run to the finished code; `FitsL` only passes
  through them.
* `finMonoBwdL_of_abs`: (BWD) of a straight by route (B), every gate.
* `finMonoBwdL_of_all`: the same from the roots of the walk over answers.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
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

/-- **(RUN-BWD) at the root**: where the closed code behind `+run` returns under an exact oracle, the reference
returns, on a subject that fits at every library. -/
def RunBwdDoneHL (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX (gul := gul) O code env.need env.rets → FitsL (gul := gul) code nm subj →
    (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) of a straight by arguments under an exact oracle**, for a subject that fits at every library. -/
def FinBwdXL (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
    OracleX (gul := gul) O code need rts → FitsL (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    (execEntry libT O st str vals trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) of a straight by subject under an exact oracle**, for a subject that fits at every library. -/
def FinMonoBwdXL (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX (gul := gul) O code need rts → FitsL (gul := gul) code nm subj →
    (execEntry libT O st str [subj] trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) of a straight by arguments, at every scry gate**: where the straight returns under a backward
oracle, the reference returns, on a subject that fits at every library. -/
def FinBwdL (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
    OracleBwd (gul := gul) O code need rts → TraceBlind O → FitsL (gul := gul) code nm subj →
    SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    (execEntry libT O st str vals trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) at `mono` `&`, at every scry gate**: `FinBwdL` for a straight by subject. -/
def FinMonoBwdL (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleBwd (gul := gul) O code need rts → TraceBlind O → FitsL (gul := gul) code nm subj →
    (execEntry libT O st str [subj] trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-! ## 2. (RUN-BWD) at the root, every gate -/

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
    (fun lib' O' => @Run lib' ⟨⟩ σ (World.enter O' st trace) s1 nex.th (about subj nex.th.there nex.laz whole) gul Rets.one)
    hO
    (fun lib' O' a hl hle ha =>
      Run_lib_mono hl _ _ _ _ gul Rets.one a (Run_mono (gul := gul) hle st trace s1 nex.th _ a ha))
    (Z := fun _ => True) (fun _ _ _ => trivial)
    (fun lib' O' ask mk0 hA hOO hs _ => hL lib' O' st trace subj ask mk0 hA hOO (hF lib') hs)
    hpT hsT hrT hrun

/-! ## 3. The steps from the run to the finished code (the subject's `FitsL` passes through) -/

/-- (BWD) of a straight by subject under an exact oracle, from (RUN-BWD) at the root. -/
theorem finMonoBwdXL_of_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hR : ∀ nex s1, runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      RunBwdDoneHL (gul := gul) env code nm s1 nex) :
    FinMonoBwdXL (gul := gul) env.need env.rets code nm str := by
  obtain ⟨nex, s1, hr, _, _, hE⟩ := fin_mono_open (gul := gul) env snd code nm hc hen h
  intro σ O st trace subj hO hF hrun0
  refine hR nex s1 hr O st trace subj hO hF ?_
  rw [← hE O st trace subj, Option.isSome_map]; exact hrun0

/-- (BWD) of a straight by arguments from its form under an exact oracle, by the hybrid oracle (`hybL_exact`). -/
theorem finBwdL_of_exact {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm}
    {str : Straight TM} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : FinBwdXL (gul := gul) need rts code b nm str) : FinBwdL (gul := gul) need rts code b nm str := by
  intro σ O st trace subj vals hO hT hf hx hv hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have ha' := execEntry_mono (hybL_le (gul := gul) code need O) str st vals trace gul a ha
  exact h (hybL (gul := gul) code need O) st trace subj vals
    (hybL_exact hO hT hdet hdetT (argsDet_of_needDet hdet hdetT)) hf hx hv (by rw [ha']; rfl)

/-- (BWD) of a straight by subject from its form under an exact oracle, by the hybrid oracle (`hybL_exact`). -/
theorem finMonoBwdL_of_exact {need : Bell → Option NeedOrd} {rts : Bell → Option Rets}
    {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : FinMonoBwdXL (gul := gul) need rts code nm str) : FinMonoBwdL (gul := gul) need rts code nm str := by
  intro σ O st trace subj hO hT hf hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have ha' := execEntry_mono (hybL_le (gul := gul) code need O) str st [subj] trace gul a ha
  exact h (hybL (gul := gul) code need O) st trace subj
    (hybL_exact hO hT hdet hdetT (argsDet_of_needDet hdet hdetT)) hf (by rw [ha']; rfl)

/-! ## 4. (BWD) of a straight by route (B), every gate -/

/-- **(BWD) of the code by subject, by route (B), at every scry gate.** -/
theorem finMonoBwdL_of_abs (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    {str : Straight TM} (h : unaryDone env snd nm = some str)
    (hL : ∀ (lib' : Lib) nex s1,
      runModel true env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      @RunEqO lib' ⟨⟩ env code nm CGoalL.done (GenSf.ofGen gen0) s1 nex gul Rets.one)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinMonoBwdL (gul := gul) env.need env.rets code nm str :=
  finMonoBwdL_of_exact h1 h2
    (finMonoBwdXL_of_run env snd code nm (hc libS) (hen libS) h
      (fun nex s1 hr => runBwdDoneHL_of_abs env code nm s1 nex
        (fun lib' => @runDoneOH_of_runEqO lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') s1 nex hr
          (hL lib' nex s1 hr))
        hpT hsT hrT))

/-! ## 5. From the roots of the walk over answers, every gate -/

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
    FinMonoBwdL (gul := gul) env.need env.rets code nm str :=
  finMonoBwdL_of_abs env snd code nm hc hen h
    (fun lib' nex s1 hr => @runEqO_of_runEqA lib' ⟨⟩ gul env code nm CGoalL.done (GenSf.ofGen gen0)
      s1 nex Rets.one (@runEqA_rootH lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') nex s1 hr))
    hpT hsT hrT h1 h2

end Formalization.SkaModel.RunSpec
