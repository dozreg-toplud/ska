import proofs.Total.RetInd
import proofs.Model.Ska.Member

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The run of a function body at mono `|` returns

`member` runs `+run` of the nomm of a function on `[%done ~]` from the empty state (Hoon 3638; `memberRes`,
`proofs/Model/Ska/Member.lean`: `runModel false env snd nm %done ~ (GenSf.ofGen gen0)`).  The invariants
of the induction are ESTABLISHED there: `Fresh` of the empty state is `fresh_gen0` (its maps are empty), and
the goal `%done` asks nothing (`GoalPre` is `True`).  They are KEPT by the cases (`runKeeps_of`).

What `runBody_ret` still takes, each named once:

* (HINTED) `Hinted env.cod nm`, (CALLED) `Called env nm` and (N10-AXIS) `Axis10 nm`: static, on the nomm and
  the tables of `CallEnv`;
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

/-- **The run of a function body at mono `|` returns**, and hands back the bundle (`RunPost`). -/
theorem runBody_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd)
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) :
    ∃ r s', runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runKeeps_of hs hso nm hc hx hh CGoalL.done [] _ fresh_gen0 trivial

/-- The same at the instance of `+sound`: (SND) is a theorem there, and (SOF) stays as
`SofOK env (sndOf code)`. -/
theorem runBody_ret_inst {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) :
    ∃ r s', runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runBody_ret (sndOK_sndOf code) he hh hc hx

end Formalization.SkaModel.Total
