import lemmas.Total.RetInd
import lemmas.Run.Model.Ska.Member

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The run of a function body at mono `|` returns (track TOT, run five, 2026-12-17)

`member` runs `+run` of the nomm of a function on `[%done ~]` from the empty state (Hoon 3552; `memberRes`,
`lemmas/Run/Model/Ska/Member.lean`: `runModel false env snd ~ nm %done ~ (GenSf.ofGen gen0)`).  The invariants
of the induction are ESTABLISHED there: `Fresh` of the empty state is `fresh_gen0` (its maps are empty), and
the goal `%done` asks nothing (`GoalPre` is `True`).  They are KEPT by the cases (`runKeeps_of`).

What `runBody_ret` still takes, each named once:

* (HINTED) `Hinted env.cod nm`, (CALLED) `Called env nm` and (N10-AXIS) `Axis10 nm`: static, on the nomm and
  the tables of `CallEnv`;
* (SND) `SndOK snd`, (SOF) `SofOK env snd`: PROVED of the instances (`sndOK_sndOf`; `sofOK_sofTest` and, for
  the driver's test `sofTestS`, `sofOK_sofTestS` of `SofS.lean`): `runBody_ret_inst` has no (SND) and takes
  (SOF) as `SofOK env (sndOf code)`.

Since run seven (2026-12-20) there is no work list: `OpenCases` is gone.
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
    ∃ r s', runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runKeeps_of hs hso nm hc hx hh Option.none CGoalL.done [] _ fresh_gen0 trivial

/-- The same at the instance of `+sound`: (SND) is gone.  (SOF) stays as `SofOK env (sndOf code)` (run ten: it
was `env.sof = sofTest ..`), so that both tests are covered: `sofOK_sofTest` (the model test) and
`sofOK_sofTestS` (`lemmas/Total/SofS.lean`: the test of the driver model, a crash read as `&`). -/
theorem runBody_ret_inst {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) :
    ∃ r s', runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runBody_ret (sndOK_sndOf code) he hh hc hx

end Formalization.SkaModel.Total
