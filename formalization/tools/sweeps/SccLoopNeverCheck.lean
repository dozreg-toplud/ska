import checks.Sweep
import checks.Ska.SccLoopNeverCheck

/-!
# The full sweeps of `checks/Ska/SccLoopNeverCheck.lean` (moved by track T5, 2026-12-07)

The 75 sweep compiles of the set `mean` (`allOk`, 534 s of the file's 572 s) and the 66 `%done` compiles of
the set `never` (`doneOk`, 30 s), record by record (`allOk` and `doneOk` are `List.all` over the records,
so this is the same claim as the guards at `bea76ba6`).  Run from `formalization/` (in no library; `checks`
built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/SccLoopNeverCheck.lean
-/

namespace Formalization.SkaModel.SccLoop.NeverCheck
open Formalization.SkaModel.SccLoop.ShapeRegCheck (allOk)
open Formalization.Sweep

def sweepsNever : List (IO Bool) := [
  sweepAll "allOk ShapeMeanData.recs ShapeMeanData.codes" ShapeMeanData.recs
    fun r => allOk [r] ShapeMeanData.codes,
  sweepAll "doneOk HintNeverData.regs HintNeverData.codes" HintNeverData.regs
    fun g => doneOk [g] HintNeverData.codes]

end Formalization.SkaModel.SccLoop.NeverCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.NeverCheck.sweepsNever
