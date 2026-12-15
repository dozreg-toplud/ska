import lemmas.RunS.RunSixSoft

/-! # The result in the shape of `lawRUNS` (track RN1, 2026-12-15)

`lawRUNS` (`lemmas/Run/RunSoft.lean`) is the statement (RUN) with soft calls open that the harness executes.
`Law` of a nomm gives its instance at that nomm, with the premises that `lawRUNS` does not have written out:

* `law_flat_lawRUNS`: toward a goal without a need (`%done`, `%pick`);
* `law_next_lawRUNS`: toward `[%next laz th]`.

The premises that `lawRUNS` does not have: `StOK` of the state, `GoalOK` or `GoalN` of the goal, `StatPre` (the
goal's need has no pair of two `%none`s, no two entries at one block, no pair inside a `%lax` part), riders
apart in registers from each other and from the goal's need (`RidersApart`), no rider that lacks a part under
`%done` (`DoneRiders`), and, at `mono` `|`, clause 1 of (LABEL) for the goal's need (`LabApart`: no other request
is at a soft label that an entry of the need is at) and (PIECE) of the goal's need (`SoftPiece`: the live soft
entries of a call and its recorded requests hold disjoint pieces of the callee's need), at `mono` `&` a state with
no soft call open (`SoftNone`).  No premise speaks
of the state after the call: the soft calls that the call leaves open are part of the meaning (`RunS`).

**`six_lawRUNS`**, **`six_lawRUNS_H`**: the two at `[%6 p q r]` from `law_sixS` and `law_six_H`, so from the laws
of `p`, `q` and `r` alone.  **`six_lawRUNS0`**: the instance of `six_lawRUNS` for a goal whose need has no entry
at a soft label (milestone M1), with no premise `LabApart` and no premise `SoftPiece`.

`needsOK_of_okS`, `wOld_of_old`: the shared premise `w.okS` of `lawRUNS` gives `NeedsOK` and `WOld`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem needsOK_of_okS {s : GenSf TM} {ls : List (Lazy LS)} (hok : StOK s) (h : stateOKS s ls = true) :
    NeedsOK s ls := by
  simp only [stateOKS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  intro l hl
  obtain ⟨⟨_, hr⟩, he⟩ := h.2 l hl
  refine ⟨fun r hr' => hr r hr', fun q hq => EntAt.lt hok ?_⟩
  rcases he q hq with ⟨h1, h2⟩ | h2
  · exact Or.inl ⟨by rw [isSome_unpM]; exact h1, Option.isNone_iff_eq_none.1 h2⟩
  · exact Or.inr h2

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

/-- **`lawRUNS` at a nomm that has `Law`, toward a goal without a need**, from a well-formed state. -/
theorem law_flat_lawRUNS {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (L : Law G pre run env code nm) (s0 s1 : GenSf TM) (goal : CGoalL LS)
    (region : List Nat) (nex : NextL LS) (h : run goal region s0 = some (nex, s1)) (hflat : Flat goal)
    (hp0 : pre s0) (hok : StOK s0) (hg : GoalOK s0 goal) (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true) (hA : RidersApart rs) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need) (hF : Fits code nm subj)
    (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds := by
  obtain ⟨_, _, E⟩ := L.flat goal region s0 s1 nex h hflat hp0 hok hg hpre
  rw [goalNeeds_flat hflat, List.nil_append] at hw
  simp only [World.okS, Bool.and_eq_true] at hw
  exact E w subj rs fuel f (wOld_of_old hw.2) (needsOK_of_okS hok hw.1) hA hD hO hF hrd hs

/-- **`lawRUNS` at a nomm that has `Law`, toward `[%next laz th]`**, from a well-formed state, for a need that
`G` holds of, when no other request is at a soft label that an entry of the need is at. -/
theorem law_next_lawRUNS {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (L : Law G pre run env code nm) (s0 s1 : GenSf TM) (laz : Lazy LS)
    (th : Jmp) (region : List Nat) (nex : NextL LS) (h : run (CGoalL.next laz th) region s0 = some (nex, s1))
    (hp0 : pre s0) (hok : StOK s0) (hg : GoalN s0 laz th) (hG : G s0 laz)
    (hpre : StatPre s0 (CGoalL.next laz th) region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds (CGoalL.next laz th) ++ rs.map (·.1)) = true)
    (hA : RidersApart ((laz, A 0, whole) :: rs)) (hLA : LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleOK w.O code env.need) (hF : Fits code nm subj)
    (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 nm (CGoalL.next laz th) nex subj f f' rs).blur.holds := by
  obtain ⟨_, _, E⟩ := L.next laz th region s0 s1 nex h hp0 hok hg hG hpre
  have hw' : w.okS s0 (laz :: rs.map (·.1)) = true := hw
  simp only [World.okS, Bool.and_eq_true] at hw'
  have hN : NeedsOK s0 (rs.map (·.1)) := fun l hl => needsOK_of_okS hok hw'.1 l (List.mem_cons_of_mem _ hl)
  exact E w subj rs fuel f (wOld_of_old hw'.2) hN hA hLA hO hF hrd hs

/-- A need with no entry at a soft label has clause 1 of (LABEL) for nothing. -/
theorem LabApart.of_noSoft {s : GenSf TM} {laz : Lazy LS} (hns : NoSoftEnt s laz) (others : List Req) :
    LabApart s laz others :=
  fun q hq hsome => by rw [hns.entries hq] at hsome; cases hsome

/-- The goal is well formed in the state: `GoalN` of a goal with a need, `GoalOK` of a goal without one. -/
def GoalW (s : GenSf TM) : CGoalL LS → Prop
  | CGoalL.next laz th => GoalN s laz th
  | goal => GoalOK s goal

/-- **`lawRUNS` at `[%6 p q r]`, `mono` `|`, toward every goal whose need (PIECE) holds of** (`SoftPiece`), the entries of
the need at blocks or at soft labels, whatever soft calls are open before and after, from the laws of `p`, `q` and
`r`.  The premise `GoalW` is `GoalOK` of a goal without a need and `GoalN` of a goal with one, the riders are apart
from the goal's need as well, and no other request is at a soft label that an entry of the goal's need is at. -/
theorem six_lawRUNS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : Law NoSoftEnt AnySoft (runLCS2 env snd sup p) env code p)
    (hq : Law NoSoftEnt AnySoft (runLCS2 env snd sup q) env code q)
    (hr : Law NoSoftEnt AnySoft (runLCS2 env snd sup r) env code r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hpc : ∀ laz ∈ goalNeeds goal, SoftPiece s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds := by
  have h' : runLCS2 env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have L := law_sixS env snd code sup p q r hp hq hr
  cases goal with
  | next laz th =>
    have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
    exact law_next_lawRUNS L s0 s1 laz th region nex h' trivial hok hg (hpc laz hm) hpre w subj rs fuel f hw hA
      (hLA laz hm) hO hF hrd hs
  | done =>
    exact law_flat_lawRUNS L s0 s1 _ region nex h' trivial trivial hok hg hpre w subj rs fuel f hw hA hD hO hF hrd
      hs
  | pick z o =>
    exact law_flat_lawRUNS L s0 s1 _ region nex h' trivial trivial hok hg hpre w subj rs fuel f hw hA hD hO hF hrd
      hs

/-- **`lawRUNS` at `[%6 p q r]`, `mono` `|`, toward every goal whose need has no entry at a soft label** (milestone
M1): the instance of `six_lawRUNS`, where (PIECE) and `LabApart` hold for nothing. -/
theorem six_lawRUNS0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : Law NoSoftEnt AnySoft (runLCS2 env snd sup p) env code p)
    (hq : Law NoSoftEnt AnySoft (runLCS2 env snd sup q) env code q)
    (hr : Law NoSoftEnt AnySoft (runLCS2 env snd sup r) env code r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hns : ∀ laz ∈ goalNeeds goal, NoSoftEnt s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds :=
  six_lawRUNS env snd code sup p q r hp hq hr s0 s1 goal region nex h hok hg
    (fun laz hl => SoftPiece.of_noSoft (hns laz hl)) hpre w subj rs fuel f hw hA hD
    (fun laz hl => LabApart.of_noSoft (hns laz hl) _) hO hF hrd hs

/-- **`lawRUNS` at `[%6 p q r]`, `mono` `&`, toward every goal**, from a state with no soft call open, under the
same premises. -/
theorem six_lawRUNS_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) (hp : Law AnyEnt SoftNone (runH env snd sup p) env code p)
    (hq : Law AnyEnt SoftNone (runH env snd sup q) env code q)
    (hr : Law AnyEnt SoftNone (runH env snd sup r) env code r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj (Nomm.n6 p q r)).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds := by
  have h' : runH env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1) := by
    simpa [runModel, runH] using h
  have L := law_six_H env snd code sup p q r hp hq hr
  cases goal with
  | next laz th =>
    exact law_next_lawRUNS L s0 s1 laz th region nex h' hp0 hok hg trivial hpre w
      subj rs fuel f hw hA (LabApart.of_noSoft (NoSoftEnt.of_none hok hp0 laz) _) hO hF hrd hs
  | done =>
    exact law_flat_lawRUNS L s0 s1 _ region nex h' trivial hp0 hok hg hpre w subj rs fuel f hw hA hD hO hF hrd hs
  | pick z o =>
    exact law_flat_lawRUNS L s0 s1 _ region nex h' trivial hp0 hok hg hpre w subj rs fuel f hw hA hD hO hF hrd hs

end Formalization.SkaModel.RunSpec
