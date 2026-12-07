import checks.Sweep
import checks.Ska.SccLoopSoftShapeCheck

/-!
# The full sweeps of `checks/Ska/SccLoopSoftShapeCheck.lean` (moved by track T5, 2026-12-07)

`infoOk`, `outOk`, `compOk` (both `sof`) at all 174 compiles of the corpus, the 9 compiles of SCCs with a
soft call, and the 5 compiles where `sof` matters: the same expressions compared with the same values as
the guards at `bea76ba6` (74 s of the file's 76 s).  Run from `formalization/` (in no library; `checks`
built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/SccLoopSoftShapeCheck.lean
-/

namespace Formalization.SkaModel.SccLoop.SoftShapeCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck
open Formalization.Sweep

def sweepsSS : List (IO Bool) := [
  Formalization.Sweep.sweepAll "all.all infoOk" all infoOk,
  Formalization.Sweep.sweepAll "all.all outOk" all outOk,
  Formalization.Sweep.sweepAll "all.all (compOk fun _ _ => true)" all (compOk fun _ _ => true),
  Formalization.Sweep.sweepAll "all.all (compOk fun _ _ => false)" all (compOk fun _ _ => false),
  Formalization.Sweep.sweep "(all.filter fun a => (sccOf a).any (·.soft != [])).length" (fun a b => decide (a = b))
    (fun _ => (all.filter fun a => (sccOf a).any (·.soft != [])).length) 9,
  Formalization.Sweep.sweep "(all.filter fun a => !compOkNS a).length" (fun a b => decide (a = b))
    (fun _ => (all.filter fun a => !compOkNS a).length) 5,
  Formalization.Sweep.sweep "(all.filter fun a => !compOkNS a).all fun a => a.mode == Mode.done && a.soft != []" (· == ·)
    (fun _ => (all.filter fun a => !compOkNS a).all fun a => a.mode == Mode.done && a.soft != []) true]

end Formalization.SkaModel.SccLoop.SoftShapeCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.SoftShapeCheck.sweepsSS
