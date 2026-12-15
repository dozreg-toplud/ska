import lemmas.Run.RunSixLaw

/-! # The result in the shape of `lawRUN` (track RN1, 2026-12-15)

`lawRUN` (`lemmas/Run/LawRun.lean`) is the statement (RUN) that the harness executes.  `Law` of a nomm gives its
instance at that nomm, with the premises that `lawRUN` does not have written out:

* `law_flat_lawRUN`: toward a goal without a need (`%done`, `%pick`);
* `law_next_lawRUN`: toward `[%next laz th]`.

The premises that `lawRUN` does not have: `StOK` of the state, `GoalOK` or `GoalN` of the goal, `StatPre` (the
goal's need has no pair of two `%none`s, no two entries at one block, no pair inside a `%lax` part), riders
apart in registers from each other and from the goal's need (`RidersApart`), no rider that lacks a part under
`%done` (`DoneRiders`), and no soft call open at the end.

**`six_lawRUN`**, **`six_lawRUN_H`**: the two at `[%6 p q r]` from `law_six` and `law_six_H`, so from the laws of
`p`, `q` and `r` alone.

`needsOK_of_ok`, `wOld_of_old`: the shared premise `w.ok` of `lawRUN` gives `NeedsOK` and `WOld`.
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
  obtain ⟨⟨_, hr⟩, he⟩ := h.2 l hl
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

/-- **`lawRUN` at a nomm that has `Law`, toward a goal without a need**, from a well-formed state, with no soft
call open at the end. -/
theorem law_flat_lawRUN {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (L : Law run env code nm) (s0 s1 : GenSf TM) (goal : CGoalL LS)
    (region : List Nat) (nex : NextL LS) (h : run goal region s0 = some (nex, s1)) (hflat : Flat goal)
    (hok : StOK s0) (hg : GoalOK s0 goal) (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true) (hA : RidersApart rs) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need) (hF : Fits code nm subj)
    (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUN w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 := by
  obtain ⟨_, E⟩ := (L.flat goal region s0 s1 nex h hflat).2 hsf hok hg hpre
  rw [goalNeeds_flat hflat, List.nil_append] at hw
  simp only [World.ok, Bool.and_eq_true] at hw
  obtain ⟨f', hE⟩ := E w subj rs fuel f (wOld_of_old hw.2) (needsOK_of_ok hw.1) hA hD hO hF hrd hs
  refine ⟨f', ?_⟩
  unfold Eqn.holdsIn
  rw [if_pos hsf]
  exact hE

/-- **`lawRUN` at a nomm that has `Law`, toward `[%next laz th]`**, from a well-formed state, with no soft call
open at the end. -/
theorem law_next_lawRUN {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (L : Law run env code nm) (s0 s1 : GenSf TM) (laz : Lazy LS)
    (th : Jmp) (region : List Nat) (nex : NextL LS) (h : run (CGoalL.next laz th) region s0 = some (nex, s1))
    (hok : StOK s0) (hg : GoalN s0 laz th) (hpre : StatPre s0 (CGoalL.next laz th) region)
    (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds (CGoalL.next laz th) ++ rs.map (·.1)) = true)
    (hA : RidersApart ((laz, A 0, whole) :: rs))
    (hO : OracleOK w.O code env.need) (hF : Fits code nm subj)
    (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUN w code fuel s0 s1 nm (CGoalL.next laz th) nex subj f f' rs).blur.holdsIn w s1 := by
  obtain ⟨_, E⟩ := (L.next laz th region s0 s1 nex h).2 hsf hok hg hpre
  have hw' : w.ok s0 (laz :: rs.map (·.1)) = true := hw
  simp only [World.ok, Bool.and_eq_true] at hw'
  have hN : NeedsOK s0 (rs.map (·.1)) := fun l hl => needsOK_of_ok hw'.1 l (List.mem_cons_of_mem _ hl)
  obtain ⟨f', hE⟩ := E w subj rs fuel f (wOld_of_old hw'.2) hN hA hO hF hrd hs
  refine ⟨f', ?_⟩
  unfold Eqn.holdsIn
  rw [if_pos hsf]
  exact hE

/-- The goal is well formed in the state: `GoalN` of a goal with a need, `GoalOK` of a goal without one. -/
def GoalW (s : GenSf TM) : CGoalL LS → Prop
  | CGoalL.next laz th => GoalN s laz th
  | goal => GoalOK s goal

/-- **`lawRUN` at `[%6 p q r]`, `mono` `|`, toward every goal**, from the laws of `p`, `q` and `r`.  The premise
`GoalW` is `GoalOK` of a goal without a need and `GoalN` of a goal with one, and the riders are apart from the
goal's need as well. -/
theorem six_lawRUN (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : Law (runLCS2 env snd sup p) env code p)
    (hq : Law (runLCS2 env snd sup q) env code q) (hr : Law (runLCS2 env snd sup r) env code r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    ∃ f', (eqRUN w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holdsIn w s1 := by
  have h' : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have L := law_six env snd code sup p q r hp hq hr
  cases goal with
  | next laz th =>
    exact law_next_lawRUN L s0 s1 laz th region nex h' hok hg hpre hsf w subj rs fuel f hw hA hO hF hrd hs
  | done =>
    exact law_flat_lawRUN L s0 s1 _ region nex h' trivial hok hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd
      hs
  | pick z o =>
    exact law_flat_lawRUN L s0 s1 _ region nex h' trivial hok hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd
      hs

/-- **`lawRUN` at `[%6 p q r]`, `mono` `&`, toward every goal**, under the same premises. -/
theorem six_lawRUN_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : Law (runH env snd sup p) env code p)
    (hq : Law (runH env snd sup q) env code q) (hr : Law (runH env snd sup r) env code r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    ∃ f', (eqRUN w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holdsIn w s1 := by
  have h' : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1) := by
    simpa [runModel, runH] using h
  have L := law_six_H env snd code sup p q r hp hq hr
  cases goal with
  | next laz th =>
    exact law_next_lawRUN L s0 s1 laz th region nex h' hok hg hpre hsf w subj rs fuel f hw hA hO hF hrd hs
  | done =>
    exact law_flat_lawRUN L s0 s1 _ region nex h' trivial hok hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd
      hs
  | pick z o =>
    exact law_flat_lawRUN L s0 s1 _ region nex h' trivial hok hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd
      hs

end Formalization.SkaModel.RunSpec
