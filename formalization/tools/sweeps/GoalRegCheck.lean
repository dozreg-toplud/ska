import checks.Sweep
import checks.Ska.GoalRegCheck

/-!
# The full sweep of `checks/Ska/GoalRegCheck.lean` (moved by track T5, 2026-12-07)

`fails` at all 501 `%done` runs (the default `sl := id`): the same expression compared with the same value
as the guard at `bea76ba6` (61 s of the file's 62 s).  Run from `formalization/` (in no library; `checks`
built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/GoalRegCheck.lean
-/

namespace Formalization.SkaModel.SccLoop.GoalRegCheck
open Formalization.Sweep

def sweepsGR : List (IO Bool) := [
  Formalization.Sweep.sweep "fails (all records: sl := id)" (· == ·) (fun _ => (fails : List Nat))
    [0, 0, 0, 0, 264, 78, 157, 0, 125, 0, 0, 0, 0, 139, 485, 501, 101, 69, 0, 0, 421, 0]]

end Formalization.SkaModel.SccLoop.GoalRegCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.GoalRegCheck.sweepsGR
