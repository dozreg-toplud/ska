import lemmas.Run.RunSixS

/-! # The result in the shape of `lawRUN` (track RN1, 2026-12-10)

`six_flat_lawRUN`, `six_flat_lawRUN_H`: the instance of `lawRUN` (`lemmas/Run/LawRun.lean`) at `[%6 p q r]` that
`six_flat` and `six_flat_H` (`RunSixS.lean`) give, with its premises and its conclusion in the words of
`lawRUN`.  The premises that `lawRUN` does not have are listed in the statement: the hypotheses of the induction
((RUN) and the static law of the three runs), a goal without a need, `StOK` and `StatPre` of the state, `GoalOK`
of the goal, riders apart from each other (`RidersApart`), no rider that lacks a part under `%done`
(`DoneRiders`), no soft call open at the end.  Both branches of the size test of
line 4280.

`needsOK_of_ok`, `wOld_of_old`: the shared premise `w.ok` of `lawRUN` gives `NeedsOK` and `WOld` of `RunEq`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem needsOK_of_ok {s : GenSf TM} {ls : List (Lazy LS)} (h : stateOK s ls = true) : NeedsOK s ls := by
  simp only [stateOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro l hl
  obtain ⟨hr, he⟩ := h.2 l hl
  refine ⟨fun r hr' => hr r hr', fun q hq => ?_⟩
  rw [isSome_unpM]
  exact he q hq

theorem wOld_of_old {w : World σ} {s : GenSf TM} {ls : List (Lazy LS)} (h : w.old s ls = true) : WOld w s ls := by
  simp only [World.old, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine ⟨fun k x hk => h.1 (k, x) ((TreapMap.mem_tap _ _ _).2 hk), fun q hq => ?_⟩
  obtain ⟨ho, hr⟩ := h.2 q hq
  exact ⟨ho, fun r hr' => ⟨(hr r hr').1, fun l hl hc => by
    have := (hr r hr').2 l hl
    rw [List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this hc⟩⟩

theorem goalNeeds_flat {goal : CGoalL LS} (hflat : Flat goal) : goalNeeds goal = [] := by
  cases goal with
  | next laz th => cases hflat
  | _ => rfl

/-- **`lawRUN` at `[%6 p q r]`, `mono` `|`**, for a goal without a need, a well-formed state, and no soft
call open at the end; from (RUN) for the three calls of `$`. -/
theorem six_flat_lawRUN (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLaw env snd code sup p) (hq : RunLaw env snd code sup q)
    (hr : RunLaw env snd code sup r) (Sp : StatLaw (runLCS2 env snd sup p)) (Sq : StatLaw (runLCS2 env snd sup q))
    (Sr : StatLaw (runLCS2 env snd sup r)) (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat)
    (nex : NextL LS) (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hflat : Flat goal) (hok : StOK s0) (hg : GoalOK s0 goal) (hpre : StatPre s0 goal region)
    (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)) (fuel : Nat)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true) (hA : RidersApart rs) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    (eqRUN w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj rs).blur.holdsIn w s1 := by
  have h' : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have hgw : GoalW s0 goal := by cases goal <;> first | exact hg | cases hflat
  obtain ⟨_, E⟩ := (six_flat env snd code sup p q r hp hq hr Sp Sq Sr goal region s0 s1 nex h' hflat hsf hok
    hgw hpre).1
  rw [goalNeeds_flat hflat, List.nil_append] at hw
  simp only [World.ok, Bool.and_eq_true] at hw
  unfold Eqn.holdsIn
  rw [if_pos hsf]
  exact E w subj rs fuel (wOld_of_old hw.2) (needsOK_of_ok hw.1) hA hD hO hF hrd hs

/-- **`lawRUN` at `[%6 p q r]`, `mono` `&`**, under the same premises. -/
theorem six_flat_lawRUN_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : RunLawH env snd code sup p) (hq : RunLawH env snd code sup q)
    (hr : RunLawH env snd code sup r) (Sp : StatLaw (runH env snd sup p)) (Sq : StatLaw (runH env snd sup q))
    (Sr : StatLaw (runH env snd sup r)) (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat)
    (nex : NextL LS) (h : runModel true env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hflat : Flat goal) (hok : StOK s0) (hg : GoalOK s0 goal) (hpre : StatPre s0 goal region)
    (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List (Lazy LS × Noun)) (fuel : Nat)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true) (hA : RidersApart rs) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    (eqRUN w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj rs).blur.holdsIn w s1 := by
  have h' : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1) := by
    simpa [runModel, runH] using h
  have hgw : GoalW s0 goal := by cases goal <;> first | exact hg | cases hflat
  obtain ⟨_, E⟩ := (six_flat_H env snd code sup p q r hp hq hr Sp Sq Sr goal region s0 s1 nex h' hflat hsf
    hok hgw hpre).1
  rw [goalNeeds_flat hflat, List.nil_append] at hw
  simp only [World.ok, Bool.and_eq_true] at hw
  unfold Eqn.holdsIn
  rw [if_pos hsf]
  exact E w subj rs fuel (wOld_of_old hw.2) (needsOK_of_ok hw.1) hA hD hO hF hrd hs

end Formalization.SkaModel.RunSpec
