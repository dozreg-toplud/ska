import lemmas.RunS.RunSeven
import lemmas.RunS.RunZero
import lemmas.RunS.RunTwo
import lemmas.RunS.RunTop

/-! # The closure of (RUN) over the proved cases of `$` (track RN1, round of 2026-12-16)

`Cls nm`: every case of `$` that the run of `nm` goes through is a proved case.  ONE CONSTRUCTOR PER PROVED CASE:
the class grows by a constructor when a case is proved, and `closes` grows by one line.

As it stands (2026-12-16): `[%0 ax]`, `[%1 k]`, `[%6 p q r]`, `[%7 p q]`, and the indirect call `[%2 p q ~]`
(`info` is `~`: the callee is not known at compile time).

* `closesE`: `Cls nm → Law .. nm` for every `sup`, `mono` `|`, in a class `Ents E` of needs given entry by entry
  that has (PIECE), FROM the law of `[%1 k]` in that class.  The other cases ask nothing of the class but what
  `law_sixS` asks.
* `closes0`: the instance at the class of the needs with no entry at a soft label, where `[%1 k]` is `law_one`.
* `closes_H`: the twin at `mono` `&`, in every class given entry by entry, with no premise on the class.

The one premise beside `Cls nm` is `CodeOK libT code`, on the table: `[%7 p q]` needs it (`RunSeven.lean`).

The tops for a nomm of the class: `cls_lawRUNS0` (`mono` `|`, soft calls open), `cls_lawRUNS_H` (`mono` `&`),
`cls_lawRUN`, `cls_lawRUN_H` (the shape of `lawRUN`, no soft call open at the end).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- **The nomms whose every case of `$` is proved.**  One constructor per proved case. -/
inductive Cls : Nomm → Prop where
  | zero (ax : Nat) : Cls (Nomm.n0 ax)
  | one (k : Noun) : Cls (Nomm.n1 k)
  | six {p q r : Nomm} : Cls p → Cls q → Cls r → Cls (Nomm.n6 p q r)
  | seven {p q : Nomm} : Cls p → Cls q → Cls (Nomm.n7 p q)
  /-- the indirect call: `info` is `~` (Hoon line 3962) -/
  | two {p q : Nomm} : Cls p → Cls q → Cls (Nomm.n2 p q none)

/-- **The closure, `mono` `|`, in a class of needs with (PIECE), from the law of `[%1 k]` in that class**: every
nomm of `Cls` has `Law`, for every `sup`. -/
theorem closesE (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hPc : ∀ s q, E s q → PieceQ s q)
    (hone : ∀ sup k, Law (Ents E) AnySoft (runLCS2 env snd sup (Nomm.n1 k)) env code (Nomm.n1 k))
    {nm : Nomm} (h : Cls nm) : ∀ sup, Law (Ents E) AnySoft (runLCS2 env snd sup nm) env code nm := by
  induction h with
  | zero ax => exact fun sup => law_zero env snd code sup ax hE
  | one k => exact fun sup => hone sup k
  | six _ _ _ ihp ihq ihr =>
    exact fun sup => law_sixS env snd code sup _ _ _ hE hPc (ihp sup) (ihq sup) (ihr sup)
  | seven _ _ ihp ihq => exact fun sup => law_seven env snd code sup _ _ hc (ihp sup) (ihq _)
  | two _ _ ihp ihq => exact fun sup => law_two_none env snd code sup _ _ hE (ihp sup) (ihq sup)

/-- **The closure, `mono` `|`, in the class of the needs with no entry at a soft label**, with no premise on
the class. -/
theorem closes0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) {nm : Nomm} (h : Cls nm) :
    ∀ sup, Law (Ents NoSoftQ) AnySoft (runLCS2 env snd sup nm) env code nm :=
  closesE env snd code hc EntClass.noSoft
    (fun s q (h : HoonMap.get s.sofp q.o = none) p hp => by rw [h] at hp; cases hp)
    (fun sup k => law_one env snd code sup k) h

/-- **The closure, `mono` `&`**, from a state with no soft call open, in every class of needs given entry by
entry. -/
theorem closes_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) {E : GenSf TM → Req → Prop} (hE : EntClass E) {nm : Nomm} (h : Cls nm) :
    ∀ sup, Law (Ents E) SoftNone (runH env snd sup nm) env code nm := by
  induction h with
  | zero ax => exact fun sup => law_zero_H env snd code sup ax hE
  | one k => exact fun sup => law_one_H env snd code sup k hE
  | six _ _ _ ihp ihq ihr => exact fun sup => law_six_H env snd code sup _ _ _ hE (ihp sup) (ihq sup) (ihr sup)
  | seven _ _ ihp ihq => exact fun sup => law_seven_H env snd code sup _ _ hc (ihp sup) (ihq _)
  | two _ _ ihp ihq => exact fun sup => law_two_none_H env snd code sup _ _ hE (ihp sup) (ihq sup)

/-- The class is inhabited as meant.  The formula `[%7 [%0 3] [%6 [%0 2] [%1 0] [%0 3]]]` takes the tail of the
subject, tests the head of that, and hands back 0 or the tail of it: every case of it is a proved case. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (sup : Option Nomm) :
    Law (Ents NoSoftQ) AnySoft
      (runLCS2 env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3)))) env code
      (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3))) :=
  closes0 env snd code hc (by repeat constructor) sup

/-- The same at `mono` `&`, in the class of the round. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (sup : Option Nomm) :
    Law (Ents (PieceE env.need)) SoftNone
      (runH env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3)))) env code
      (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n0 3))) :=
  closes_H env snd code hc (EntClass.piece env.need) (by repeat constructor) sup

/-- With the indirect call.  The formula `[%7 [%0 3] [%2 [%0 3] [%0 2]]]` takes the tail of the subject, a pair
of a formula and a subject, and runs the formula on the subject: the callee is not known at compile time. -/
example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (sup : Option Nomm) :
    Law (Ents NoSoftQ) AnySoft
      (runLCS2 env snd sup (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) none))) env code
      (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) none)) :=
  closes0 env snd code hc (by repeat constructor) sup

example (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (hc : CodeOK libT code)
    (sup : Option Nomm) :
    Law (Ents (PieceE env.need)) SoftNone
      (runH env snd sup (Nomm.n6 (Nomm.n0 2) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 6) none) (Nomm.n1 (A 0)))) env code
      (Nomm.n6 (Nomm.n0 2) (Nomm.n2 (Nomm.n0 1) (Nomm.n0 6) none) (Nomm.n1 (A 0))) :=
  closes_H env snd code hc (EntClass.piece env.need) (by repeat constructor) sup

/-! ## The tops for a nomm of the class -/

/-- **`lawRUNS` at every nomm of `Cls`, `mono` `|`, toward every goal whose need has no entry at a soft label**,
whatever soft calls are open before and after. -/
theorem cls_lawRUNS0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hcl : Cls nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal) (hG : ∀ laz ∈ goalNeeds goal, NoSoftEnt s0 laz)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hLA : ∀ laz ∈ goalNeeds goal, LabApart s0 laz (ridersE rs ++ w.frames))
    (hO : OracleOK w.O code env.need)
    (hF : Fits code nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds :=
  law_lawRUNS env snd code sup nm (closes0 env snd code hc hcl sup) s0 s1 goal region nex h hok hg
    (fun laz hl => Ents.noSoft_iff.2 (hG laz hl)) hpre w subj rs fuel f hw hA hD hLA hO hF hrd hs

/-- **`lawRUNS` at every nomm of `Cls`, `mono` `&`, toward every goal**, from a state with no soft call open. -/
theorem cls_lawRUNS_H (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hcl : Cls nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hp0 : SoftNone s0) (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.okS s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUNS w code fuel s0 s1 nm goal nex subj f f' rs).blur.holds :=
  law_lawRUNS_H EntClass.noSoft env snd code sup nm (closes_H env snd code hc EntClass.noSoft hcl sup) s0 s1 goal
    region nex h hp0 hok hg hpre w subj rs fuel f hw hA hD hO hF hrd hs

/-- **`lawRUN` at every nomm of `Cls`, `mono` `|`**: the shape of `lawRUN` of `LawRun.lean` (the world and the
state as `World.ok` has them, no soft call open at the end), with the premises that `lawRUN` does not have. -/
theorem cls_lawRUN (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hcl : Cls nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUN w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN EntClass.noSoft env snd code sup nm (closes0 env snd code hc hcl sup) s0 s1 goal region nex h hok hg
    hpre hsf w subj rs fuel f hw hA hD hO hF hrd hs

/-- **`lawRUN` at every nomm of `Cls`, `mono` `&`.** -/
theorem cls_lawRUN_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hcl : Cls nm)
    (s0 s1 : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS)
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1))
    (hok : StOK s0)
    (hg : GoalW s0 goal)
    (hpre : StatPre s0 goal region) (hsf : softFree s1 = true)
    (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form)
    (hw : w.ok s0 (goalNeeds goal ++ rs.map (·.1)) = true)
    (hA : RidersApart ((goalNeeds goal).map (fun l => (l, A 0, whole)) ++ rs)) (hD : DoneRiders goal rs)
    (hO : OracleOK w.O code env.need)
    (hF : Fits code nm subj) (hrd : ∀ x ∈ rs, ridesOn env.cod nm x.1 x.2.1 = true)
    (hs : (nommF libT (A 0) code fuel w.trace subj nm).isSome = true) :
    ∃ f', (eqRUN w code fuel s0 s1 nm goal nex subj f f' rs).blur.holdsIn w s1 :=
  law_lawRUN_H EntClass.noSoft env snd code sup nm (closes_H env snd code hc EntClass.noSoft hcl sup) s0 s1 goal
    region nex h hok hg hpre hsf w subj rs fuel f hw hA hD hO hF hrd hs

end Formalization.SkaModel.RunSpec
