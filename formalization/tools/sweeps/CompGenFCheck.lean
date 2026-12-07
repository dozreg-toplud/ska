import checks.Sweep
import checks.Ska.CompGenFCheck

/-!
# The full sweeps of `checks/Ska/CompGenFCheck.lean` (moved by track T5, 2026-12-07)

famA's `tallyF` (the 245 `%6`, 22,050 runs, 24 subjects) and famB (`all6`: the 41,330 runs that re-point
an entry, 8 subjects; K1 fails on 2,526 of the 167,816 re-pointed entries): the same expressions compared
with the same values as the guards at `bea76ba6` (178 s of the file's 185 s).  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/CompGenFCheck.lean
-/

namespace Formalization.SkaModel.Comp.GenFCheck
open Nock Lazy SixCheck GenCheck Formalization.Sweep

def sweepsF : List (IO Bool) := [
  sweep "famA: tallyF GenCheck.runP sixes (flatGoals LSXCheck.jumps statesH) SixCheck.subjects false" (· == ·)
    (fun _ => tallyF GenCheck.runP sixes (flatGoals LSXCheck.jumps statesH) SixCheck.subjects false)
    (472500, 0, 288540, 209100, 0, 0, 263808),
  sweep "famB: repRuns GenCheck.runP all6 (flatGoals [jmp0 1] [genAtH 4 4])" (· == ·)
    (fun _ => repRuns GenCheck.runP all6 (flatGoals [jmp0 1] [genAtH 4 4])) 41330,
  sweep "famB: tallyF GenCheck.runP all6 (flatGoals [jmp0 1] [genAtH 4 4]) subs8 true" (· == ·)
    (fun _ => tallyF GenCheck.runP all6 (flatGoals [jmp0 1] [genAtH 4 4]) subs8 true)
    (204094, 0, 168408, 167816, 2526, 0, 167816)]

end Formalization.SkaModel.Comp.GenFCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Comp.GenFCheck.sweepsF
