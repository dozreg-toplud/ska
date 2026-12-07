import checks.Sweep
import checks.Ska.KidKeptCheck

/-!
# The full sweeps of `checks/Ska/KidKeptCheck.lean` (moved by track O50g, 2026-12-07)

O40's kept-edge levels after every pass of every round on all 1,076 raw straights (261 s of the file's 263 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidKeptCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck KidRubWitness KidKeptCheck Formalization.Sweep

namespace Formalization.SkaModel.KidKeptCheck.Sweeps

def sweepsKK : List (IO Bool) := [
  sweep "corpusK false, every pass" (· == ·) (fun _ => corpusK false 2 []) (1076, 7628, 535, 1, [], [])]

end Formalization.SkaModel.KidKeptCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidKeptCheck.Sweeps.sweepsKK
