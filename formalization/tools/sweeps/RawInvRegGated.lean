import checks.Sweep
import checks.Ska.RawInvRegGated

/-!
# The full sweeps of `checks/Ska/RawInvRegGated.lean` (moved by track T5, 2026-12-07)

`Gated` on all 1,076 raw straights (immediates put back, and as they are), and after the model's structural
loop: the same expressions compared with the same values as the guards at `bea76ba6` (107 s of the file's
109 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvRegGated.lean
-/

open Formalization SkaModel RawInvRegCheck RawInvRegFold RawInvRegGated Formalization.Sweep

namespace Formalization.SkaModel.RawInvRegGated.Sweeps

def sweepsGated : List (IO Bool) := [
  sweep "Gated on the raw straights, immediates put back (gatedL, muL)" (· == ·)
    (fun _ => let rs := data.map fun c => (c.idx, gatedL c.nargs (unmug c.blks), muL (unmug c.blks))
      (rs.length, (rs.filter fun r => !r.2.1).map (·.1), (rs.map (·.2.2)).sum, (rs.filter fun r => r.2.2 != 0).length))
    (1076, [], 265, 25),
  sweep "Gated on the data as it is: the 7 that fail" (· == ·)
    (fun _ => (data.filter fun c => !gatedL c.nargs c.blks).map (·.idx)) [96, 116, 165, 550, 591, 867, 984],
  sweep "Gated after the structural loop (structOut)" (· == ·)
    (fun _ => (data.filter fun c => match structOut (unmug c.blks) with
      | some l' => !gatedL c.nargs l'
      | none => true).map (·.idx)) []]

end Formalization.SkaModel.RawInvRegGated.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.RawInvRegGated.Sweeps.sweepsGated
