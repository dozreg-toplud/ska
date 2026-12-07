import checks.Sweep
import checks.Ska.KidSearchCheck

/-!
# The full sweeps of `checks/Ska/KidSearchCheck.lean` (moved by track O50g, 2026-12-07)

The model's `+alias` after the structural loop keeps `ReadsIn` on all four real straights (`aliasReads`; 319 s of the file's 320 s), element by element.  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidSearchCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck Formalization.Sweep

namespace Formalization.SkaModel.KidSearchCheck.Sweeps

def sweepsKSe : List (IO Bool) := [
  sweepAll "aliasReads on the four real straights" realNoKid fun p => aliasReads p.1 (blks p)]

end Formalization.SkaModel.KidSearchCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidSearchCheck.Sweeps.sweepsKSe
