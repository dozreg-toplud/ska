import checks.Sweep
import checks.Ska.DoneFinCheck

/-!
# The full sweeps of `checks/Ska/DoneFinCheck.lean` (moved by track T5, 2026-12-07)

`doneFin` at every record of the first three sets, and `entSummary`, `emitSummary`, `reqSummary` at all 501
`%done` runs (the default `sl := id`): the same expressions compared with the same values as the guards at
`bea76ba6` (67 s of the file's 89 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/DoneFinCheck.lean
-/

namespace Formalization.SkaModel.SccLoop.DoneFinCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)
open Formalization.Sweep

def sweepsDF : List (IO Bool) := [
  Formalization.Sweep.sweepAll "HintRegCheck.regs.all doneFin == all6" HintRegCheck.regs
    fun g => doneFin (HintRegCheck.envG g) HintRegCheck.snd g.d == all6,
  Formalization.Sweep.sweepAll "HintSoftCheck.regs.all doneFin == all6" HintSoftCheck.regs
    fun g => doneFin (HintSoftCheck.envG g) HintSoftCheck.snd g.d == all6,
  Formalization.Sweep.sweepAll "HintSoftCheck.regsM.all doneFin == all6" HintSoftCheck.regsM
    fun g => doneFin (HintSoftCheck.envM g) HintSoftCheck.sndM g.d == all6,
  Formalization.Sweep.sweep "entSummary false" (· == ·) (fun _ => entSummary false)
    ([163, 127, 74, 65, 89, 9], (List.range 9).map fun _ => (0, 0)),
  Formalization.Sweep.sweep "entSummary true" (· == ·) (fun _ => entSummary true)
    ([163, 161, 74, 65, 89, 9], (List.range 9).map fun _ => (0, 0)),
  Formalization.Sweep.sweep "emitSummary false" (· == ·) (fun _ => emitSummary false) ((List.range 11).map fun _ => 0, 0),
  Formalization.Sweep.sweep "emitSummary true" (· == ·) (fun _ => emitSummary true) ((List.range 11).map fun _ => 0, 0),
  Formalization.Sweep.sweep "reqSummary false" (· == ·) (fun _ => reqSummary false) (138, [0, 0, 0]),
  Formalization.Sweep.sweep "reqSummary true" (· == ·) (fun _ => reqSummary true) (443, [0, 0, 0])]

end Formalization.SkaModel.SccLoop.DoneFinCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.DoneFinCheck.sweepsDF
