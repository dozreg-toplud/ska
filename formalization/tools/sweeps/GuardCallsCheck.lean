import checks.Sweep
import checks.Glue.GuardCallsCheck

/-!
# The full sweep of `checks/Glue/GuardCallsCheck.lean` (moved by track T5, 2026-12-07)

`InvA` (`blocksOKAB`) at the three stages of the 990 runs of `enumDX8` (one nomm in 8 of `enumDX`): every
stage of every run meets it.  The same expression compared with the same value as the guard at `bea76ba6`
(136 s of the file's 136 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/GuardCallsCheck.lean
-/

namespace Formalization.SkaModel.Glue.GuardCallsCheck
open Formalization.Sweep

def sweepsGC : List (IO Bool) := [
  sweep "tallyS enumDX8" (· == ·) (fun _ => tallyS enumDX8) [0, 990, 0, 0, 0]]

end Formalization.SkaModel.Glue.GuardCallsCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Glue.GuardCallsCheck.sweepsGC
