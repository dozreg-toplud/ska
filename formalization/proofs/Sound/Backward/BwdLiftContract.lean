import proofs.Sound.Backward.BwdLiftTop
import proofs.Sound.Backward.BwdLiftTrace
import proofs.Sound.Compile.FinInlineW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), the lift of route (B): the backward clause of the contract at every scry gate


The `L` forms of `BwdLiftFin.lean` and `BwdLiftTop.lean` give the clause at every gate.  This file has the steps from
them to the forms the contract reads: `FinBwdL.toX`, `FinMonoBwdL.toX`.

WHAT IS TAKEN AT EVERY LIBRARY (plain `∀ lib' : Lib`): `CodeOK`, (FOL), and inside `NaryOKBL` / `MonoOKBL` the
`EnvOK` and `SureRead` of the environment.  At the section's library only: (NEED-DET) in its two directions, the
total facts (PURE-T), (SURE-READ-T) of the environment, and (CALL-TRACE) in its `L` form (`TraceInL`,
`BwdLiftTrace.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The statement -/

theorem FinBwdL.toX {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwdL (gul := gul) need rts code b nm str) :
    FinBwdXL (gul := gul) need rts code b nm str :=
  fun O st trace subj vals hO => h O st trace subj vals hO.bwd (hO.fwd 0).trace

theorem FinMonoBwdL.toX {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwdL (gul := gul) need rts code nm str) :
    FinMonoBwdXL (gul := gul) need rts code nm str :=
  fun O st trace subj hO => h O st trace subj hO.bwd (hO.fwd 0).trace

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

end

end Formalization.SkaModel.RunSpec
