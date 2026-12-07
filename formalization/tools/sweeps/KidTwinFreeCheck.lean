import checks.Sweep
import checks.Ska.KidTwinFreeCheck

/-!
# The full sweeps of `checks/Ska/KidTwinFreeCheck.lean` (moved by track O50g, 2026-12-07)

O44's twin-free levels after every pass of every round on all 1,076 raw straights (260 s of the file's 261 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidTwinFreeCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness Formalization.Sweep

namespace Formalization.SkaModel.KidTwinFreeCheck.Sweeps

def sweepsKT : List (IO Bool) := [
  sweep "corpusK true, every pass" (· == ·) (fun _ => corpusK true 2 []) (1076, 7628, 535, 1, [], [])]

end Formalization.SkaModel.KidTwinFreeCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidTwinFreeCheck.Sweeps.sweepsKT
