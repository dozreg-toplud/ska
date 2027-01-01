import proofs.Total.RetInd
import proofs.Model.Ska.Member

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The run of a function body at mono `|` returns

`member` runs `+run` of the nomm of a function on `[%done ~]` from the empty state (Hoon 4204; `memberRes`,
`proofs/Model/Ska/Member.lean`: `runModel false env snd nm %done ~ (GenSf.ofGen gen0)`).  The invariants
of the induction are ESTABLISHED there: `Fresh` of the empty state is `fresh_gen0` (its maps are empty), and
the goal `%done` asks nothing (`GoalPre` is `True`).  They are KEPT by the cases (`runKeeps_of`).

What `runBody_ret` still takes, each named once:

* (HINTED) `Hinted env.cod nm`, (CALLED) `Called env nm` and (N10-AXIS) `Axis10 nm`: static, on the nomm and
  the tables of `CallEnv`;
* (DONE-FIT) `DoneFit env.mine nm`: static, on the nomm and the shape `mine` of the function (the asserts
  `?> =(~ mine)` of the returning leaves); a statement that has the run in hand has it by `doneFit_of_run`;
* (SND) `SndOK snd`, (SOF) `SofOK env snd`: at the instance `sndOf` (SND) is `sndOK_sndOf`, so `runBody_ret_inst` takes only
  (SOF), as `SofOK env (sndOf code)`.  (SOF) says that the test `sof` of the environment makes a call soft only where
  `+cell-sound` fails on the sock `a` in the info of the `%2` and the callee's need; it does not read `snd`, and keeps
  the parameter so that the statements that take it keep their form.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`Fresh` holds at the entry of a function body**: the empty state. -/
theorem fresh_gen0 : Fresh (GenSf.ofGen (gen0 : Gen TM)) :=
  fun l _ => ⟨HoonMap.get_empty l, HoonMap.get_empty l, HoonMap.get_empty l, TermB.empty (Nat.succ_pos 0)⟩

/-- **A run toward `%done` that returned fits the shape of the function**: it did not reach one of the asserts
`?> =(~ mine)` of the returning leaves `[%3]`, `[%4]`, `[%5]`, which stand where `+run` hands the goal `%done` on
(both branches of `%6`, the second formula of `%7`, the formula under a hint that is not emitted).  So a statement
that has the run in hand needs no hypothesis (DONE-FIT). -/
theorem doneFit_of_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : ∀ (nm : Nomm) (region : List Nat)
    (s : GenSf TM) (x : NextL LS × GenSf TM), runLCS2 env snd nm CGoalL.done region s = some x →
    DoneFit env.mine nm
  | Nomm.cons _ _, _, _, _, _ => trivial
  | Nomm.n0 _, _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _, _ => trivial
  | Nomm.n2 _ _ _, _, _, _, _ => trivial
  | Nomm.n10 _ _ _, _, _, _, _ => trivial
  | Nomm.n12 _ _, _, _, _, _ => trivial
  | Nomm.mean _ _ _ _ _, _, _, _, _ => trivial
  | Nomm.n3 p, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    show env.mine = Rets.one
    generalize env.mine = m at h
    cases m with
    | one => rfl
    | pair a b => cases h
  | Nomm.n4 p, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    show env.mine = Rets.one
    generalize env.mine = m at h
    cases m with
    | one => rfl
    | pair a b => cases h
  | Nomm.n5 p q, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    show env.mine = Rets.one
    generalize env.mine = m at h
    cases m with
    | one => rfl
    | pair a b =>
      obtain ⟨rp, s1, -, h⟩ := bindO_some h
      obtain ⟨rq, s2, -, h⟩ := bindO_some h
      obtain ⟨o, s3, h3, -⟩ := bindO_some h
      cases h3
  | Nomm.n6 p q r, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    obtain ⟨n1, s1, h1, h⟩ := bindO_some h
    obtain ⟨n0, s2, h2, -⟩ := bindO_some h
    exact ⟨doneFit_of_run env snd q region s1 _ h2, doneFit_of_run env snd r region s _ h1⟩
  | Nomm.n7 p q, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    obtain ⟨n, s1, h1, -⟩ := bindO_some h
    exact doneFit_of_run env snd q region s _ h1
  | Nomm.n11s tag q body, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    cases ht : hintStatic tag with
    | true => exact Or.inl ht
    | false =>
      rw [ht] at h
      exact Or.inr (doneFit_of_run env snd q region s _ h)
  | Nomm.n11d tag hh q body, region, s, x, h => by
    rw [runLCS2_step] at h
    simp only [stepS] at h
    cases ht : hintDynamic tag with
    | true => exact Or.inl ht
    | false =>
      rw [ht] at h
      obtain ⟨n, s1, h1, -⟩ := bindO_some h
      exact Or.inr (doneFit_of_run env snd q region s _ h1)

/-- The same of the run of a function body. -/
theorem doneFit_of_body {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {r : NextL LS} {s' : GenSf TM}
    (h : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s')) : DoneFit env.mine nm :=
  doneFit_of_run env snd nm [] _ _ h

/-- The same of the record `res` of `member`: it is made behind the run of the body. -/
theorem doneFit_of_memberRes {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {hel fre : Cape}
    {x : MemRes LS × GenSf TM} (h : memberRes env snd nm less hel fre = some x) : DoneFit env.mine nm := by
  unfold memberRes at h
  cases less with
  | void => cases h
  | mk cape dat =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨nex, g1⟩, hrun, -⟩ := h
    exact doneFit_of_body hrun

/-- The same of the result of `member` at `%done`. -/
theorem doneFit_of_memberDone {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {hel fre : Cape}
    {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) : DoneFit env.mine nm := by
  unfold memberDone at h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨r, st⟩, hres, -⟩ := h
    exact doneFit_of_memberRes hres

/-- (DONE-FIT) where it is at hand: a hypothesis of the context, or the run, the record or the result of `member`
that the context has.  The default of the last argument of `memberRes_ret` (`ColBake.lean`), so that a statement
with the run in hand calls it as before. -/
macro "done_fit" : tactic =>
  `(tactic| first
    | assumption
    | exact doneFit_of_body ‹_›
    | exact doneFit_of_memberRes ‹_›
    | exact doneFit_of_memberDone ‹_›)

/-- **The run of a function body at mono `|` returns**, and hands back the bundle (`RunPost`).  (DONE-FIT): the
formula fits the shape `mine` of the function; the driver has it (`doneFit_mine`, `RetsDone.lean`). -/
theorem runBody_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd)
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hdf : DoneFit env.mine nm) :
    ∃ r s', runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runKeeps_of hs hso nm hc hx hh CGoalL.done [] _ fresh_gen0 trivial (fun _ => hdf)

/-- The same at the instance of `+sound`: (SND) is a theorem there, and (SOF) stays as
`SofOK env (sndOf code)`. -/
theorem runBody_ret_inst {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hdf : DoneFit env.mine nm) :
    ∃ r s', runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runBody_ret (sndOK_sndOf code) he hh hc hx hdf

end Formalization.SkaModel.Total
