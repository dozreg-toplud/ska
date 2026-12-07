import checks.Sweep
import checks.Ska.KidPassCheck

/-!
# The full sweeps of `checks/Ska/KidPassCheck.lean` (moved by track O50g, 2026-12-07)

The levels `argsIn` after every pass of every round on all 1,076 raw straights (246 s of the file's 263 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidPassCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck Formalization.Sweep

namespace Formalization.SkaModel.KidPassCheck.Sweeps

def sweepsKP : List (IO Bool) := [
  sweep "corpus, every pass" (· == ·) (fun _ => KidPassCheck.corpus data) (1076, 7628, 535, 1, [])]

end Formalization.SkaModel.KidPassCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidPassCheck.Sweeps.sweepsKP
