import checks.Sweep
import checks.Glue.BakeDirSix

/-!
# The full run of `checks/Glue/BakeDirSix.lean` (track B26, 2026-12-09)

`ParkSix`'s contract on all 2,064 harness nomms (the guard there runs every 4th).  Run from
`formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/BakeDirSix.lean
-/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck
open Formalization.Sweep

def sweepsSix : List (IO Bool) := [
  Formalization.Sweep.sweep "contract six2064" (· == ·) (fun _ => contract six2064)
    ([49536, 0, 0, 0, 0, 0, 0, 0, 0, 0], [49536, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [4128, 23736, 5160, 16512, 0, 0, 0, 0, 0, 0], [1806, 7482, 5160, 4128, 0, 0, 0, 0, 0, 0],
     [148608, 0, 0, 0, 0, 0, 0, 0, 0, 0], 28336, 2592)]

end Formalization.SkaModel.SccLoop.BakeDirCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.BakeDirCheck.sweepsSix
