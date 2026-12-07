import checks.Sweep
import checks.Ska.CompGenCheck

/-!
# The full sweeps of `checks/Ska/CompGenCheckB.lean` (moved by track T5, 2026-12-07)

`famB` and `famC` of the check of `RunOKG` (README Gaps 12.39), the same expressions compared with the
same values as the guards at `bea76ba6`.  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/CompGenCheckB.lean
-/

namespace Formalization.SkaModel.Comp.GenCheck
open Nock Lazy SixCheck Formalization.Sweep

def sweepsB : List (IO Bool) := [
  -- famB: `all6` (a `%6` in every position) under the 30 flat goals: 154,350 runs, no clause fails.
  sweep "famB: tallyG runP all6 (flatGoals [jmp0 1] [genAtH 4 4])" (· == ·)
    (fun _ => tallyG runP all6 (flatGoals [jmp0 1] [genAtH 4 4]))
    (154350, 0, 96906, [],
      [("c:nodup", 96906), ("c:askNodup", 8196), ("c:labEq", 92412), ("c:growU", 41330), ("c:frontA", 41330),
       ("c:flat", 153310), ("c:tree1", 57675)]),
  -- famC: the 245 `%6` and the 7 branches under the 300 goals that runs of `gensP` leave: 75,600 runs.
  sweep "famC: tallyG runP (sixes ++ brs) goalsP" (· == ·)
    (fun _ => tallyG runP (sixes ++ brs) goalsP)
    (75600, 0, 46980, [],
      [("c:nodup", 46980), ("c:askNodup", 720), ("c:labEq", 46080), ("c:growU", 53750), ("c:frontA", 53750),
       ("c:flat", 74340), ("c:tree1", 49666)])]

end Formalization.SkaModel.Comp.GenCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Comp.GenCheck.sweepsB
