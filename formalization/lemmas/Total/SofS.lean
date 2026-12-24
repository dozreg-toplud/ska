import lemmas.Total.ColPes
import lemmas.Fin.FinEnvDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SOF) at the test of the driver model (track TOT, run ten, 2026-12-20)

`SofOK env snd` (RetCall.lean) is the one thing the totality proofs read of `CallEnv.sof`: the test of a direct
call holds only where `+sound` fails (Hoon 4020).  It is proved here of the SECOND instance, the test
`sofTestS` of the finish track's driver model (`lemmas/Fin/FinEnvDef.lean`; a crash of `+need-soft` or of
`+hinted` read as `&`), beside `sofOK_sofTest` (the test `sofTest`, a crash read as `|`).  Since run ten
`runBody_ret_inst`, `memberRes_ret`, `memberFinish_ret`, `memberDone_first_ret`, `memberDone_ret` and
`memberDone_pes_ret` take `SofOK env (sndOf code)` (generalized in place: the proofs read nothing else of the
test), so both instances apply: pass `sofOK_sofTest he` or `sofOK_sofTestS he`.  `runBody_ret_instS` is the
first of them written out at the driver's test.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.RunSpec.Drv (sofTestS)

/-- **(SOF) of the driver's test** `sofTestS`: it holds only where `+sound` fails. -/
theorem sofOK_sofTestS {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod : Bell → Option Bool}
    {sure : Bell → NeedOrd} (h : env.sof = sofTestS snd cod sure) : SofOK env snd := by
  intro m p q b nd hh
  rw [h] at hh
  simp only [sofTestS, Bool.and_eq_true, Bool.not_eq_true'] at hh
  exact hh.1

/-- The run of a function body at mono `|` returns in an environment whose test is the driver's `sofTestS`. -/
theorem runBody_ret_instS {env : CallEnv} {code : Bell → Option Nomm} {cod : Bell → Option Bool}
    {sure : Bell → NeedOrd} (he : env.sof = sofTestS (sndOf code) cod sure)
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) :
    ∃ r s', runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runBody_ret_inst (sofOK_sofTestS he) hh hc hx

end Formalization.SkaModel.Total
