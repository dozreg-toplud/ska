import checks.Sweep
import checks.Ska.CompSixNxCheck

/-!
# The full sweeps of `checks/Ska/CompSixNxCheck.lean` (moved by track T5, 2026-12-07)

`tallyT` of the 245 `%6` (the four phases), the semantic clause on `all6` (`semU`) and the tag clause on
the branches and `all6` (`tagTally`): the same expressions compared with the same values as the guards at
`bea76ba6` (113 s of the file's 117 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/CompSixNxCheck.lean
-/

namespace Formalization.SkaModel.Comp.SixNxCheck
open Nock Lazy SixCheck Formalization.Sweep

def sweepsNx : List (IO Bool) := [
  sweep "tallyT sixes" (· == ·) (fun _ => tallyT sixes)
    [("S", 5880, 0, []), ("K", 5840, 0, []),
      ("F", 15640, 0, [("growKeep", 15640), ("growNew", 15640)]), ("L", 2040, 0, [("growKeep", 440), ("growNew", 440)])],
  sweep "semU all6" (· == ·) (fun _ => semU all6) (5145, 5145, 123480, 123480),
  sweep "tagTally (brs ++ all6)" (· == ·) (fun _ => tagTally (brs ++ all6)) (123648, 0, 0, 27168)]

end Formalization.SkaModel.Comp.SixNxCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Comp.SixNxCheck.sweepsNx
