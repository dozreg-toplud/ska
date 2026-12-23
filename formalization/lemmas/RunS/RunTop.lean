import lemmas.RunS.RunSixSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The result in the shape of `lawRUNSA` (track RN1, 2026-12-15, restated 2026-12-16)

`lawRUNSA` (`lemmas/Run/RunSoft.lean`) is the statement (RUN) with soft calls open that the harness executes.
`LawA` of a nomm gives its instance at that nomm, with the premises that `lawRUNSA` does not have written out:

* `law_flat_lawRUNS`: toward a goal without a need (`%done`, `%pick`);
* `law_next_lawRUNS`: toward `[%next laz th]`;
* **`law_lawRUNS`**, **`law_lawRUNS_H`**: the two together, toward every goal, at `mono` `|` and at `mono` `&`.

The premises that `lawRUNSA` does not have: `StOK` of the state, `GoalOK` or `GoalN` of the goal, `StatPre` (the
goal's need has no pair of two `%none`s, no two entries at one block, no pair inside a `%lax` part), riders
apart in registers from each other and from the goal's need (`RidersApart`), no rider that lacks a part under
`%done` (`DoneRiders`), and, at `mono` `|`, clause 1 of (LABEL) for the goal's need (`LabApart`: no other request
is at a soft label that an entry of the need is at) and the class `G` of the law for the goal's need (for the
class of the round, (PIECE): the live soft entries of a call and its recorded requests hold disjoint pieces of
the callee's need, and the need in the record of the call is the need of the callee in `env`), at `mono` `&` a
state with no soft call open (`SoftNone`).  No premise speaks of the state after the call: the soft calls that
the call leaves open are part of the meaning (`RunS`).

Since 2026-12-16 the theorems of this file are about ANY nomm that has `LawA` (the closure theorem `closes` of
`RunClose.lean` gives `LawA` of every nomm built from the proved cases).  **`six_lawRUNS`**, **`six_lawRUNS_H`**,
**`six_lawRUNS0`** are the instances at `[%6 p q r]` from `law_sixS` and `law_six_H`, so from the laws of `p`,
`q` and `r` alone, in one class.

`needsOK_of_okS`, `wOld_of_old`: the shared premise `w.okS` of `lawRUNSA` gives `NeedsOK` and `WOld`.

**`law_lawRUN`**, **`law_lawRUN_H`** (last section): the statements in the shape of `lawRUNA` (`Run`, which closes
the soft calls, no soft call open at the end), as instances of `law_lawRUNS` and `law_lawRUNS_H`, with
**`six_lawRUN`**, **`six_lawRUN_H`** at `[%6 p q r]`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

theorem needsOK_of_okS {s : GenSf TM} {ls : List (Lazy LS)} (hok : StOK s) (h : stateOKS s ls = true) :
    NeedsOK s ls := by
  simp only [stateOKS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  intro l hl
  obtain ⟨⟨_, hr⟩, he⟩ := h.2 l hl
  refine ⟨fun r hr' => hr r hr', fun q hq => EntAt.lt hok ?_⟩
  rcases he q hq with ⟨h1, h2⟩ | h2
  · exact Or.inl ⟨by rw [isSome_unpM]; exact h1, Option.isNone_iff_eq_none.1 h2⟩
  · exact Or.inr h2

theorem wOld_of_old {w : World σ} {s : GenSf TM} {ls : List (Lazy LS)} (h : w.old s ls = true)
    (hG : traceG w.trace := by wold_good) : WOld w s ls := by
  simp only [World.old, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine ⟨fun k x hk => h.1 (k, x) ((TreapMap.mem_tap _ _ _).2 hk), fun q hq => ?_, hG⟩
  obtain ⟨ho, hr⟩ := h.2 q hq
  exact ⟨ho, fun r hr' => ⟨(hr r hr').1, fun l hl hc => by
    have := (hr r hr').2 l hl
    rw [List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this hc⟩⟩

theorem goalNeeds_flat {goal : CGoalL LS} (hflat : Flat goal) : goalNeeds goal = [] := by
  cases goal with
  | next laz th => cases hflat
  | _ => rfl

/-- **`lawRUNSA` at a nomm that has `LawA`, toward a goal without a need**, from a well-formed state. -/
theorem law_flat_lawRUNS {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (L : LawA ans gul G pre run env code sup nm) (s0 s1 : GenSf TM) (goal : CGoalL LS)
    (region : List Nat) (nex : NextL LS) (h : run goal region s0 = some (nex, s1)) (hflat : Flat goal)
    (hp0 : pre s0) (hok : StOK s0) (hg : GoalOK s0 goal) (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true) (hA : RidersApart rs) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0) (hF : FitsS (gul := gul) code sup nm subj)
    (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds := by
  obtain ⟨_, _, E, _⟩ := L.flat goal region s0 s1 nex h hflat hp0 hok hg hpre
  rw [goalNeeds_flat hflat, List.nil_append] at hw
  simp only [World.okS, Bool.and_eq_true] at hw
  exact E w subj rs fuel f (wOld_of_old hw.2) (needsOK_of_okS hok hw.1) hA hD hO hF hrd hs

/-- **`lawRUNSA` at a nomm that has `LawA`, toward `[%next laz th]`**, from a well-formed state, for a need that
`G` holds of, when no other request is at a soft label that an entry of the need is at. -/
theorem law_next_lawRUNS {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (L : LawA ans gul G pre run env code sup nm) (s0 s1 : GenSf TM) (laz : Lazy LS)
    (th : Jmp) (region : List Nat) (nex : NextL LS) (h : run (CGoalL.next laz th) region s0 = some (nex, s1))
    (hp0 : pre s0) (hok : StOK s0) (hg : GoalN s0 laz th) (hG : G s0 laz)
    (hpre : StatPre s0 (CGoalL.next laz th) region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds (CGoalL.next laz th) ++ rs.map (·.1)) = true)
    (hA : RidersApart ((laz, A 0, whole) :: rs)) (hLA : LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleAtA w.O ans gul code env fuel 0) (hF : FitsS (gul := gul) code sup nm subj)
    (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm (CGoalL.next laz th) nex subj f f' rs).blur.holds := by
  obtain ⟨_, _, E, _⟩ := L.next laz th region s0 s1 nex h hp0 hok hg hG hpre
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

/-- **`lawRUNSA` at a nomm that has `LawA`, `mono` `|`, toward every goal whose need is in the class `G` of the
law**, the entries of the need at blocks or at soft labels, whatever soft calls are open before and after.  The
premise `GoalW` is `GoalOK` of a goal without a need and `GoalN` of a goal with one, the riders are apart from the
goal's need as well, and no other request is at a soft label that an entry of the goal's need is at. -/
theorem law_lawRUNS {G : GenSf TM → Lazy LS → Prop} (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (L : LawA ans gul G (EnvIf False env.need) (runLCS2 env snd sup nm) env code sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hG : ∀ laz ∈ goalNeeds goal, G s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds := by
  have h' : runLCS2 env snd sup nm goal region s0 = some (nex, s1) := by
    simpa [runModel] using h
  cases goal with
  | next laz th =>
    have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
    exact law_next_lawRUNS (gul := gul) L s0 s1 laz th region nex h' (EnvIf.any _) hok hg (hG laz hm) hpre w subj rs fuel f hw hA
      (hLA laz hm) hO hF hrd hs
  | done =>
    exact law_flat_lawRUNS (gul := gul) L s0 s1 _ region nex h' trivial (EnvIf.any _) hok hg hpre w subj rs fuel f hw hA hD hO hF hrd
      hs
  | pick z o =>
    exact law_flat_lawRUNS (gul := gul) L s0 s1 _ region nex h' trivial (EnvIf.any _) hok hg hpre w subj rs fuel f hw hA hD hO hF hrd
      hs

/-- **`lawRUNSA` at a nomm that has `LawA`, `mono` `&`, toward every goal**, from a state with no soft call open,
under the same premises.  The class of the law is any class given entry by entry: with no soft call open every
need is in it. -/
theorem law_lawRUNS_H {E : GenSf TM → Req → Prop} (hE : EntClass E) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (L : LawA ans gul (Ents E) SoftNone (runH env snd sup nm) env code sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds := by
  have h' : runH env snd sup nm goal region s0 = some (nex, s1) := by
    simpa [runModel, runH] using h
  cases goal with
  | next laz th =>
    have hns := NoSoftEnt.of_none hok hp0 laz
    exact law_next_lawRUNS (gul := gul) L s0 s1 laz th region nex h' hp0 hok hg (fun q hq => hE.blk _ _ (hns.entries hq)) hpre w
      subj rs fuel f hw hA (LabApart.of_noSoft hns _) hO hF hrd hs
  | done =>
    exact law_flat_lawRUNS (gul := gul) L s0 s1 _ region nex h' trivial hp0 hok hg hpre w subj rs fuel f hw hA hD hO hF hrd hs
  | pick z o =>
    exact law_flat_lawRUNS (gul := gul) L s0 s1 _ region nex h' trivial hp0 hok hg hpre w subj rs fuel f hw hA hD hO hF hrd hs

/-- **`lawRUNSA` at `[%6 p q r]`, `mono` `|`, toward every goal whose need is in the class**, from the laws of
`p`, `q` and `r` in the same class: any class given entry by entry whose entries have (PIECE). -/
theorem six_lawRUNS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hPc : ∀ s q, E s q → PieceQ s q) (hp : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup q) env code sup q)
    (hr : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup r) env code sup r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hG : ∀ laz ∈ goalNeeds goal, Ents E s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r)).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds :=
  law_lawRUNS (gul := gul) env snd code sup _ (law_sixS env snd code sup p q r hE hPc hp hq hr) s0 s1 goal region nex h hok hg
    hG hpre w subj rs fuel f hw hA hD hLA hO hF hrd hs

/-- **`lawRUNSA` at `[%6 p q r]`, `mono` `|`, toward every goal whose need has no entry at a soft label** (milestone
M1): the instance of `six_lawRUNS`, where the class and `LabApart` hold for nothing. -/
theorem six_lawRUNS0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hPc : ∀ s q, E s q → PieceQ s q) (hp : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup q) env code sup q)
    (hr : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup r) env code sup r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hns : ∀ laz ∈ goalNeeds goal, NoSoftEnt s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r)).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds :=
  six_lawRUNS (gul := gul) env snd code sup p q r hE hPc hp hq hr s0 s1 goal region nex h hok hg
    (fun laz hl q hq => hE.blk _ _ ((hns laz hl).entries hq)) hpre w subj rs fuel f hw hA hD
    (fun laz hl => LabApart.of_noSoft (hns laz hl) _) hO hF hrd hs

/-- **`lawRUNSA` at `[%6 p q r]`, `mono` `&`, toward every goal**, from a state with no soft call open, under the
same premises. -/
theorem six_lawRUNS_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q)
    (hr : LawA ans gul (Ents E) SoftNone (runH env snd sup r) env code sup r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r)).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNSA ans gul w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holds :=
  law_lawRUNS_H (gul := gul) hE env snd code sup _ (law_six_H env snd code sup p q r hE hp hq hr) s0 s1 goal region nex h hp0
    hok hg hpre w subj rs fuel f hw hA hD hO hF hrd hs

/-! ## The same in the shape of `lawRUNA`: no soft call open at the end

`lawRUNA` (`lemmas/Run/LawRun.lean`) is (RUN) with `Run`, which closes the soft calls by `+soft-done`.  With no soft
call open `RunS` is `Run` (`RunS_free`), so `eqRUNSA` is `eqRUNA` (`eqRUNS_free`).  No soft call open at the end
means none before: `+run` closes no soft call (`Post.soft_old`, `PostN.soft_old`; at `mono` `&` the model keeps
`soft.gen`).  And an entry of a need of `World.ok` is at a block, so at no soft label.  So the statements of the
tower without soft calls, **`law_lawRUN`** and **`law_lawRUN_H`** (at `[%6 p q r]`: **`six_lawRUN`** and
**`six_lawRUN_H`**), are instances of `law_lawRUNS` and `law_lawRUNS_H`. -/

theorem softFree_of_none {s : GenSf TM} (h : SoftNone s) : softFree s = true := by
  unfold softFree
  cases ht : TreapMap.tap s.soft with
  | nil => rfl
  | cons a l =>
    have hm : (a.1, a.2) ∈ TreapMap.tap s.soft := by rw [ht]; simp
    have hg : HoonMap.get s.soft a.1 = some a.2 := (TreapMap.mem_tap _ _ _).1 hm
    rw [h a.1] at hg; cases hg

/-- **With no soft call open `RunS` is `Run`** (`RunSFree` of `RunSoft.lean`). -/
theorem RunS_free (w : World σ) {s : GenSf TM} (hok : StOK s) (hsf : softFree s = true) (t : Jmp) (rq : List Req) :
    RunS (gul := gul) w s t rq = Run (gul := gul) w s t rq := by
  rw [Run_softFree w s t rq hsf (hok.noLabel hsf)]
  unfold RunS
  rw [← runSoft_idle]
  congr 1
  exact runSoft_frame (fun _ => True) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun o _ => (softX_inert (get_soft_of_softFree hsf o)).same (Hook.idle_inert o)) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) _ _ _ _ trivial

theorem KS_free (w : World σ) {s : GenSf TM} (hok : StOK s) (hsf : softFree s = true) (goal : CGoalL LS) (v : Noun)
    (f : Form) (rs : List Rider) : KS (gul := gul) w s goal v f rs = K (gul := gul) w s goal v f rs := by
  cases goal with
  | next laz th => exact RunS_free (gul := gul) w hok hsf _ _
  | done => rfl
  | pick z o => simp only [KS, K, RunS_free w hok hsf]

/-- **With no soft call open before and after, (RUN) with `RunS` is (RUN) with `Run`.** -/
theorem eqRUNS_free (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) {s0 s1 : GenSf TM} (hok0 : StOK s0)
    (hok1 : StOK s1) (h0 : softFree s0 = true) (h1 : softFree s1 = true) (nm : Nomm) (goal : CGoalL LS)
    (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) :
    eqRUNSA ans gul w code fuel s0 s1 nm goal nex subj f f' rs = eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs := by
  unfold eqRUNSA eqRUNA RunNexS RunNex
  rw [RunS_free w hok1 h1]
  cases nommA libT gul ans fuel w.trace subj nm with
  | none => rfl
  | some t =>
    cases t with
    | zero v => simp only [KS_free w hok0 h0]
    | one b => rfl
    | two tr => rfl

/-- The premise `World.ok` of `lawRUNA` gives the premise `World.okS` of `lawRUNSA` in a state with no soft call
open. -/
theorem okS_of_ok {w : World σ} {s : GenSf TM} {ls : List (Lazy LS)} (hok : StOK s) (hsf : softFree s = true)
    (h : w.ok s ls = true) : w.okS s ls = true := by
  have hsn := get_soft_of_softFree hsf
  have ht : TreapMap.tap s.soft = [] := by
    unfold softFree at hsf
    cases ht : TreapMap.tap s.soft with
    | nil => rfl
    | cons a l => rw [ht] at hsf; cases hsf
  have hso : softOK s = true := by
    unfold softOK
    rw [ht]
    simp only [List.all_nil, Bool.true_and, List.all_eq_true]
    intro x hx
    have hg : HoonMap.get s.sofp x.1 = some x.2 := (TreapMap.mem_tap _ _ _).1 hx
    exact hok.sofp x.1 x.2 hg
  unfold World.ok at h
  unfold World.okS
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨?_, h.2⟩
  have h1 := h.1
  unfold stateOK at h1
  unfold stateOKS
  simp only [Bool.and_eq_true] at h1 ⊢
  refine ⟨⟨⟨h1.1.1, h1.1.2⟩, hso⟩, ?_⟩
  have h2 := h1.2
  rw [List.all_eq_true] at h2 ⊢
  intro l hl
  have h3 := h2 l hl
  simp only [Bool.and_eq_true, List.all_eq_true] at h3 ⊢
  refine ⟨h3.1, fun q hq => ?_⟩
  rw [h3.2 q hq, hsn q.o]
  rfl

/-- An entry of a need of `stateOK` is at a block, so at no soft label. -/
theorem noSoftEnt_of_ok {s : GenSf TM} {ls : List (Lazy LS)} (hok : StOK s) (h : stateOK s ls = true) :
    ∀ laz ∈ ls, NoSoftEnt s laz := by
  unfold stateOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro laz hl e he
  exact hok.not_label (by
    rw [isSome_unpM]
    exact (h.2 laz hl).2 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩))

/-- **`lawRUNA` at a nomm that has `LawA`, `mono` `|`, toward every goal, with no soft call open at the end**: the
statement of the tower without soft calls, as an instance of `law_lawRUNS`.  The class of the law is any class
given entry by entry: an entry of a need of `World.ok` is at a block. -/
theorem law_lawRUN {E : GenSf TM → Req → Prop} (hE : EntClass E) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (L : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup nm) env code sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 := by
  have h' : runLCS2 env snd sup nm goal region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have hst : stateOK s0 (goalNeeds goal ++ rs.map (·.1)) = true := by
    unfold World.ok at hw
    rw [Bool.and_eq_true] at hw
    exact hw.1
  have hns : ∀ laz ∈ goalNeeds goal, NoSoftEnt s0 laz := fun laz hl =>
    noSoftEnt_of_ok hok hst laz (List.mem_append_left _ hl)
  have hG : ∀ laz ∈ goalNeeds goal, Ents E s0 laz := fun laz hl q hq => hE.blk _ _ ((hns laz hl).entries hq)
  -- the state after is well formed, and no soft call was open before: `+run` closes none
  have hpost : StOK s1 ∧ SoftNone s0 := by
    have hfree := get_soft_of_softFree hsf
    cases goal with
    | next laz th =>
      have hm : laz ∈ goalNeeds (CGoalL.next laz th) := List.mem_singleton.2 rfl
      obtain ⟨_, P, _⟩ := L.next laz th region s0 s1 nex h' (EnvIf.any _) hok hg (hG laz hm) hpre
      refine ⟨P.ok, fun o => ?_⟩
      by_cases ho : o < s0.g.bo
      · rw [← P.soft_old o ho (fun q hq p hp => by rw [(hns laz hm).entries hq] at hp; cases hp)]
        exact hfree o
      · exact hok.soft_none (by omega)
    | done =>
      obtain ⟨_, P, _⟩ := L.flat _ region s0 s1 nex h' trivial (EnvIf.any _) hok hg hpre
      refine ⟨P.ok, fun o => ?_⟩
      by_cases ho : o < s0.g.bo
      · rw [← P.soft_old o ho]; exact hfree o
      · exact hok.soft_none (by omega)
    | pick z o' =>
      obtain ⟨_, P, _⟩ := L.flat _ region s0 s1 nex h' trivial (EnvIf.any _) hok hg hpre
      refine ⟨P.ok, fun o => ?_⟩
      by_cases ho : o < s0.g.bo
      · rw [← P.soft_old o ho]; exact hfree o
      · exact hok.soft_none (by omega)
  have hsf0 := softFree_of_none hpost.2
  obtain ⟨f', hE'⟩ := law_lawRUNS (gul := gul) env snd code sup nm L s0 s1 goal region nex h hok hg hG hpre w subj
    rs fuel f (okS_of_ok hok hsf0 hw) hA hD (fun laz hl => LabApart.of_noSoft (hns laz hl) _) hO hF hrd hs
  refine ⟨f', ?_⟩
  unfold Eqn.holdsIn
  rw [if_pos hsf, ← eqRUNS_free w code fuel hok hpost.1 hsf0 hsf]
  exact hE'

/-- **`lawRUNA` at a nomm that has `LawA`, `mono` `&`, toward every goal, with no soft call open at the end**: the
statement of the tower without soft calls, as an instance of `law_lawRUNS_H`. -/
theorem law_lawRUN_H {E : GenSf TM → Req → Prop} (hE : EntClass E) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (L : LawA ans gul (Ents E) SoftNone (runH env snd sup nm) env code sup nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj nm).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 := by
  have h' : runH env snd sup nm goal region s0 = some (nex, s1) := by
    simpa [runModel, runH] using h
  have hso : s1.soft = s0.soft := (liftS_soft h').1
  have hsf0 : softFree s0 = true := by rw [← softFree_congr hso]; exact hsf
  have hsn : SoftNone s0 := get_soft_of_softFree hsf0
  have hok1 : StOK s1 := by
    cases goal with
    | next laz th =>
      exact (L.next laz th region s0 s1 nex h' hsn hok hg
        (fun q hq => hE.blk _ _ ((NoSoftEnt.of_none hok hsn laz).entries hq)) hpre).2.1.ok
    | done => exact (L.flat _ region s0 s1 nex h' trivial hsn hok hg hpre).2.1.ok
    | pick z o => exact (L.flat _ region s0 s1 nex h' trivial hsn hok hg hpre).2.1.ok
  obtain ⟨f', hE'⟩ := law_lawRUNS_H (gul := gul) hE env snd code sup nm L s0 s1 goal region nex h hsn hok hg hpre w subj
    rs fuel f (okS_of_ok hok hsf0 hw) hA hD hO hF hrd hs
  refine ⟨f', ?_⟩
  unfold Eqn.holdsIn
  rw [if_pos hsf, ← eqRUNS_free w code fuel hok hok1 hsf0 hsf]
  exact hE'

/-- **`lawRUNA` at `[%6 p q r]`, `mono` `|`, toward every goal, with no soft call open at the end**, from the laws
of `p`, `q` and `r` in one class. -/
theorem six_lawRUN (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hPc : ∀ s q, E s q → PieceQ s q) (hp : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup q) env code sup q)
    (hr : LawA ans gul (Ents E) (EnvIf False env.need) (runLCS2 env snd sup r) env code sup r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r)).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN (gul := gul) hE env snd code sup _ (law_sixS env snd code sup p q r hE hPc hp hq hr) s0 s1 goal region nex h hok
    hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd hs

/-- **`lawRUNA` at `[%6 p q r]`, `mono` `&`, toward every goal, with no soft call open at the end.** -/
theorem six_lawRUN_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q)
    (hr : LawA ans gul (Ents E) SoftNone (runH env snd sup r) env code sup r)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup (Nomm.n6 p q r) goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleAtA w.O ans gul code env fuel 0)
    (hF : FitsS (gul := gul) code sup (Nomm.n6 p q r) subj) (hrd : ∀ x ∈ rs, ridesOn env.cod (Nomm.n6 p q r) x.1 x.2.1 = true)
    (hs : (nommA libT gul ans fuel w.trace subj (Nomm.n6 p q r)).isSome = true)
    (hGt : traceG w.trace := by wold_good) :
    ∃ f', (eqRUNA ans gul w code fuel s0 s1 (Nomm.n6 p q r) goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN_H (gul := gul) hE env snd code sup _ (law_six_H env snd code sup p q r hE hp hq hr) s0 s1 goal region nex h hok
    hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd hs

end Formalization.SkaModel.RunSpec
