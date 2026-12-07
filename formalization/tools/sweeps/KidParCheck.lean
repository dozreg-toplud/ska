import checks.Sweep
import checks.Ska.KidParCheck

/-!
# The full sweeps of `checks/Ska/KidParCheck.lean` (moved by track O50g, 2026-12-07)

The soundness per map on the first three real straights (`soundK`, element by element) and the form with the parameter rule after every pass of every round on all 1,076 raw straights (`corpusK true 2 [] true`; 496 s of the file's 498 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidParCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck KidParCheck Formalization.Sweep

namespace Formalization.SkaModel.KidParCheck.Sweeps

def sweepsKPa : List (IO Bool) := [
  sweepAll "soundK on every map of the first three real straights" (realNoKid.take 3) fun p =>
    (soundK p.1 (maps (blks p))).all fun (x : Bool × List Nat) => x.1 && x.2.isEmpty,
  sweep "corpusK true with the parameter rule, every pass" (· == ·)
    (fun _ => let r := corpusK true 2 [] true; (r.1, r.2.1, r.2.2.1, r.2.2.2.2.1)) (1076, 7628, 535, [])]

end Formalization.SkaModel.KidParCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidParCheck.Sweeps.sweepsKPa
