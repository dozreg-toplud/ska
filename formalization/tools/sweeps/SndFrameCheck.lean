import checks.Sweep
import checks.Ska.SndFrameCheck

/-!
# The full sweeps of `checks/Ska/SndFrameCheck.lean` (moved by track T5, 2026-12-07)

THE CHECK of rows 10 and 9 (`SndFrame.nary`, `SndFrame.mono`) and the liveness tallies (`+sound` constant
false on the old side) over all 121 steps: the same expressions compared with the same values as the
guards at `bea76ba6` (125 s of the file's 132 s).  Run from `formalization/` (in no library; `checks`
built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/SndFrameCheck.lean
-/

namespace Formalization.SkaModel.SccLoop.SndFrameCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck
open Formalization.Sweep

def sweepsSF : List (IO Bool) := [
  Formalization.Sweep.sweep "row 10 (SndFrame.nary): tally of naryKey with sndT" (fun a b => decide (a = b))
    (fun _ => tally (allSteps.flatMap fun s => s.1.flatMap (naryKey s.1 s.2 (sndT s.1)))) [(0, 7156), (10, 3736)],
  Formalization.Sweep.sweep "row 9 (SndFrame.mono): tally of monoKey with sndT at the hinted old keys" (fun a b => decide (a = b))
    (fun _ => tally (allSteps.flatMap fun s => (s.1.filter fun k => !k.nm.noHint).flatMap (monoKey s.1 s.2 (sndT s.1))))
    [(0, 413), (10, 7)],
  Formalization.Sweep.sweep "liveness: naryKey with +sound constant false" (fun a b => decide (a = b))
    (fun _ => tally (allSteps.flatMap fun s => s.1.flatMap (naryKey s.1 s.2 (fun _ _ => false))))
    [(0, 6584), (5, 572), (10, 3736)],
  Formalization.Sweep.sweep "liveness: monoKey with +sound constant false" (fun a b => decide (a = b))
    (fun _ => tally (allSteps.flatMap fun s => (s.1.filter fun k => !k.nm.noHint).flatMap (monoKey s.1 s.2 (fun _ _ => false))))
    [(0, 42), (5, 357), (10, 7), (12, 14)]]

end Formalization.SkaModel.SccLoop.SndFrameCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.SndFrameCheck.sweepsSF
