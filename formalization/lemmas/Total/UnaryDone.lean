import lemmas.Total.UnaryRet
import lemmas.Fin.FinMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `unaryDone` returns (track TOT, run eleven, 2026-12-21)

`unaryDone` of `lemmas/Fin/FinMono.lean` (the model of `+compile-unary`) is `unaryText` of `UnaryRet.lean`; this
file is the only one of the track's run eleven that imports `lemmas/Fin`. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

theorem unaryDone_eq (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    unaryDone env snd nm = unaryText env snd nm := rfl

/-- **`+compile-unary` returns**: `unaryDone` at the instance of `+sound`, under (HINTED), (CALLED) in the form
`CalledM`, (N10-AXIS) and nothing else.  (Run twelve: the hypothesis (U-STRAIGHT) of run eleven is the theorem
`unaryStraight` of `UnaryRet.lean`.) -/
theorem unaryDone_ret {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} (hh : Hinted env.cod nm)
    (hc : CalledM env nm) (hx : Axis10 nm) : (unaryDone env (sndOf code) nm).isSome = true := by
  rw [unaryDone_eq]
  exact unaryText_ret (sndOK_sndOf code) hh hc hx

end Formalization.SkaModel.Total
