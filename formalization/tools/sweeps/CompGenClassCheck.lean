import checks.Sweep
import checks.Ska.CompGenClassCheck

/-!
# The full sweeps of `checks/Ska/CompGenClassCheck.lean` (moved by track T5, 2026-12-07)

famD under `goalsP` and under the flat goals (347 s of the file's 352 s): no clause of the class `NextGC` fails at any
sub-run.  The same expressions compared with the same values as the guards at `bea76ba6`.  Run from
`formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/CompGenClassCheck.lean
-/

namespace Formalization.SkaModel.Comp.GenCheck
open Nock Lazy SixCheck Formalization.Sweep

def sweepsClass : List (IO Bool) := [
  sweep "tallyC famD goalsP" (· == ·) (fun _ => tallyC famD goalsP) (72000, [], []),
  sweep "tallyC famD (flatGoals LSXCheck.jumps statesH)" (· == ·)
    (fun _ => tallyC famD (flatGoals LSXCheck.jumps statesH)) (21600, [], [])]

end Formalization.SkaModel.Comp.GenCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Comp.GenCheck.sweepsClass
