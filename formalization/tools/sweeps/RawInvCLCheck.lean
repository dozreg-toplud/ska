import checks.Sweep
import checks.Ska.RawInvCLCheck

/-!
# The full sweeps of `checks/Ska/RawInvCLCheck.lean` (moved by track T5, 2026-12-07)

Candidate 1 (`live1`, `live1K` with outer kills) and `topOK` on all 3,960 nomms of `enumCX`: the same
expressions compared with the same values as the guards at `bea76ba6` (97 s of the file's 114 s).  Run
from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvCLCheck.lean
-/

namespace Formalization.SkaModel.Raw
open Nock Opt Comp Lazy Formalization.Sweep

def sweepsCL : List (IO Bool) := [
  sweep "cnt (live1 CGoalL.done gen0) enumCX" (· == ·) (fun _ => cnt (live1 CGoalL.done gen0) enumCX) (3960, 0, 0),
  sweep "cnt (live1 goalY gY) enumCX" (· == ·) (fun _ => cnt (live1 goalY gY) enumCX) (3960, 0, 0),
  sweep "cnt (live1 goalP gP) enumCX" (· == ·) (fun _ => cnt (live1 goalP gP) enumCX) (3960, 0, 0),
  sweep "cnt (live1 goalB gB) enumCX" (· == ·) (fun _ => cnt (live1 goalB gB) enumCX) (3912, 0, 48),
  sweep "cnt (live1K [(1, [1])] goalY gY) enumCX" (· == ·) (fun _ => cnt (live1K [(1, [1])] goalY gY) enumCX) (3960, 0, 0),
  sweep "cnt (live1K [(1, [0])] goalB gB) enumCX" (· == ·) (fun _ => cnt (live1K [(1, [0])] goalB gB) enumCX) (3912, 0, 48),
  sweep "cnt (live1K [(1, [1]), (2, [0])] goalP gP) enumCX" (· == ·) (fun _ => cnt (live1K [(1, [1]), (2, [0])] goalP gP) enumCX) (3960, 0, 0),
  sweep "cnt (topOK) enumCX" (· == ·) (fun _ => cnt (topOK) enumCX) (3960, 0, 0)]

end Formalization.SkaModel.Raw

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.sweepsCL
