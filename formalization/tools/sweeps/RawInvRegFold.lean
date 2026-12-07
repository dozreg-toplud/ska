import checks.Sweep
import checks.Ska.RawInvRegFold

/-!
# The full sweeps of `checks/Ska/RawInvRegFold.lean` (moved by track T5, 2026-12-07)

The fold (`foldSum`, plain and `strict`) and the model's structural loop (`structInfo`) on all 1,076 raw
straights: the same expressions compared with the same values as the guards at `bea76ba6` (109 s of the
file's 123 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvRegFold.lean
-/

open Formalization SkaModel RawInvRegCheck RawInvRegFold Formalization.Sweep

namespace Formalization.SkaModel.RawInvRegFold.Sweeps

def sweepsFold : List (IO Bool) := [
  sweep "foldSum false on the 1,076" (· == ·)
    (fun _ => let rs := foldSum false
      ((rs.filter fun r => r.2.1).length, (rs.filter fun r => r.2.2.2.2.1).length,
       (rs.filter fun r => r.2.2.2.2.2.1).length,
       (rs.filter fun r => r.2.2.1 != r.2.2.2.1).map (·.1),
       (rs.filter fun r => r.2.2.2.2.2.2.1 != 0).map (·.1),
       (rs.filter fun r => r.2.2.2.2.2.2.1 != r.2.2.2.2.2.2.2).length,
       (rs.map fun r => r.2.2.1 - r.2.2.2.1).foldl (· + ·) 0))
    (1076, 1076, 1076, (fails 12).map (·.idx), (fails 12).map (·.idx), 0, 55),
  sweep "foldSum true (strict) on the 1,076" (· == ·)
    (fun _ => let rs := foldSum true
      ((rs.filter fun r => !r.2.2.2.2.1).map (·.1), (rs.filter fun r => r.2.1).length)) ([332, 591], 1076),
  sweep "structInfo false on the 1,076" (· == ·)
    (fun _ => let rs := data.map fun c => (c.idx, structInfo false c.nargs c.blks)
      ((rs.filter fun r => r.2.1).length, (rs.filter fun r => r.2.2.1).length, (rs.filter fun r => r.2.2.2.1).length,
       (rs.filter fun r => r.2.2.2.2.2.2.1).length, (rs.filter fun r => r.2.2.2.2.2.2.2.1).length,
       (rs.filter fun r => r.2.2.2.2.2.2.2.2.1 != 0).map (·.1),
       (rs.filter fun r => r.2.2.2.2.1 != r.2.2.2.2.2.1).map (·.1),
       (rs.filter fun r => r.2.2.2.2.2.2.2.2.1 != r.2.2.2.2.2.2.2.2.2).length))
    (1076, 1076, 1076, 1076, 1076, (fails 12).map (·.idx), (fails 12).map (·.idx), 0)]

end Formalization.SkaModel.RawInvRegFold.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.RawInvRegFold.Sweeps.sweepsFold
