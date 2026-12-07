import checks.Sweep
import checks.Ska.KidSrcCheck

/-!
# The full sweeps of `checks/Ska/KidSrcCheck.lean` (moved by track O50g, 2026-12-07)

Level `1` on all 1,076 raw straights and on their outputs of the structural loop (100 s of the file's 101 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidSrcCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck Formalization.Sweep

namespace Formalization.SkaModel.KidSrcCheck.Sweeps

def sweepsKS : List (IO Bool) := [
  sweep "corpus, raw" (· == ·) (fun _ => KidSrcCheck.corpus true data) (55, []),
  sweep "corpus, after the structural loop" (· == ·) (fun _ => KidSrcCheck.corpus false data) (55, [])]

end Formalization.SkaModel.KidSrcCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidSrcCheck.Sweeps.sweepsKS
