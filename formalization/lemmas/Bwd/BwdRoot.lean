import lemmas.Bwd.BwdSeven
import lemmas.Bwd.BwdMonoFin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part twelve: from the per-nomm law to the root (track BWD, run one, 2026-12-22)

(RUN-BWD) at the root call of `+run` (`RunBwdDone`, `RunBwdDoneH`: the premises of `finBwdX_of_steps` and of
`finMonoBwdX_of_run`) from the per-nomm backward law of the function's nomm toward `%done` (`RunBwdLawG`,
`BwdSeven.lean`), at the state that a compile starts from, with no rider.

* `runBwdDone_of_law` (`mono` `|`): the closed code is the open code by law 5.7 (`SoftEmit`, a statement about two
  runs of the code), which is a premise of `RunBwdDone` already.
* `runBwdDoneH_of_law` (`mono` `&`): no soft call is open behind the run, so `Run` is `RunS` (`RunS_free`).

With these the converse at a function is reduced to the backward law of its nomm, which is an induction over the
nomm with one step per constructor (`blaw_noCall`, `blaw_seven` so far). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **(RUN-BWD) at the root, `mono` `|`, from the backward law of the nomm toward the goals without a need.** -/
theorem runBwdDone_of_law (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hb : RunBwdLawG (gul := gul) AnySoft (runLCS2 env snd Option.none nm) env code Option.none nm)
    (nex : NextL LS) (s1 : GenSf TM)
    (h : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    RunBwdDone (gul := gul) env code nm s1 nex := by
  intro σ O st trace subj f hO hF hC1 hE1 hrun
  have hL := hE1 hC1 (hO.fwd 0).trace
  have h' : runLCS2 env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := h
  have B : RunBwd (gul := gul) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex :=
    hb CGoalL.done [] _ s1 nex h' trivial trivial stOK_gen0 trivial
      ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  refine B (World.enter O st trace) subj [] f
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hO (FitsS.ofNone hF)
    (fun _ hx => by cases hx) ?_
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  show (RunS (gul := gul) (World.enter O st trace) s1 nex.th
    (about subj nex.th.there nex.laz f ++ riders nex.th.there [])).isSome = true
  rw [e1, ← blur_isSome hL]
  exact hrun

/-- **(RUN-BWD) at the root, `mono` `&`, from the backward law of the nomm toward the goals without a need.** -/
theorem runBwdDoneH_of_law (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    (hb : RunBwdLawG (gul := gul) SoftNone (runH env snd Option.none nm) env code Option.none nm)
    (nex : NextL LS) (s1 : GenSf TM)
    (hr : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    RunBwdDoneH (gul := gul) env code nm s1 nex := by
  have hP := post_gen0_mono (gul := gul) env snd code nm hc hen nex s1 hr
  have hok1 := hP.ok
  obtain ⟨hsoft1, _⟩ := liftS_soft (m := runLCHR env snd true Option.none nm CGoalL.done [])
    (s := GenSf.ofGen gen0) (s' := s1) (a := nex) hr
  have hsn1 : SoftNone s1 := fun x => by rw [hsoft1]; exact HoonMap.get_empty x
  have hsf1 : softFree s1 = true := softFree_of_none hsn1
  intro σ O st trace subj hO hF hrun
  rw [← RunS_free _ hok1 hsf1] at hrun
  have h' : runH env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := hr
  have B : RunBwd (gul := gul) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex :=
    hb CGoalL.done [] _ s1 nex h' trivial (fun o => HoonMap.get_empty o) stOK_gen0 trivial
      ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  refine B (World.enter O st trace) subj [] whole
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hO (FitsS.ofNone hF)
    (fun _ hx => by cases hx) ?_
  have e1 : about subj nex.th.there nex.laz whole ++ riders nex.th.there [] =
      about subj nex.th.there nex.laz whole := by
    simp [riders]
  show (RunS (gul := gul) (World.enter O st trace) s1 nex.th
    (about subj nex.th.there nex.laz whole ++ riders nex.th.there [])).isSome = true
  rw [e1]
  exact hrun

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms runBwdDone_of_law
open Formalization.SkaModel.RunSpec in
#print axioms runBwdDoneH_of_law
