import checks.Sweep
import checks.Ska.OptGatedWitness

/-!
# The full sweeps of `checks/Ska/OptGatedWitness.lean` (moved by track T5, 2026-12-07)

The common variant (`gatedC`) on all 1,076 straights of the corpus, raw (immediates put back) and after the
model's structural loop: FALSE on the same 7.  The same expressions compared with the same values as the
guards at `bea76ba6` (76 s of the file's 76 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/OptGatedWitness.lean
-/

open Formalization SkaModel RawInvRegCheck RawInvRegFold RawInvRegGated OptGatedWitness Formalization.Sweep

namespace Formalization.SkaModel.OptGatedWitness.Sweeps

def sweepsOG : List (IO Bool) := [
  sweep "gatedC on the raw straights (immediates put back)" (· == ·)
    (fun _ => (data.filter fun c => !gatedC c.nargs (unmug c.blks)).map (·.idx)) [141, 154, 165, 470, 549, 727, 954],
  sweep "gatedC after the structural loop (structOut)" (· == ·)
    (fun _ => (data.filter fun c => match structOut (unmug c.blks) with
      | some l' => !gatedC c.nargs l'
      | none => true).map (·.idx)) [141, 154, 165, 470, 549, 727, 954]]

end Formalization.SkaModel.OptGatedWitness.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.OptGatedWitness.Sweeps.sweepsOG
