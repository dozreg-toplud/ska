import checks.Sweep
import checks.Ska.RawInvCLCheckSix

/-!
# The full sweep of `checks/Ska/RawInvCLCheckSix.lean` (moved by track T5, 2026-12-07)

The fork path: `csxS2` (the first 49 of track C's `sixes`) under the 60 flat goals with bonds: `prepB`
and the rank fail, the candidate holds.  The same expression compared with the same value as the guard at
`bea76ba6` (81 s of the file's 88 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvCLCheckSix.lean
-/

namespace Formalization.SkaModel.Raw
open Nock Opt Comp Lazy Formalization.Sweep

def sweepsSix : List (IO Bool) := [
  sweep "csxTally (fun _ _ => true) csxS2 csxGoalsL (18 modes)" (· == ·)
    (fun _ => csxTally (fun _ _ => true) csxS2 csxGoalsL
      [15, 35, 17, 37, 18, 38, 20, 40, 41, 49, 54, 55, 56, 19, 47, 60, 61, 62])
    (2940, 0, 1192, 0, [(15, 1748), (35, 1748), (17, 416), (37, 416), (41, 416), (19, 1624), (47, 1748),
      (60, 408), (61, 408), (62, 168)])]

end Formalization.SkaModel.Raw

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.sweepsSix
