import checks.Sweep
import checks.Ska.KidGateCheck

/-!
# The full sweeps of `checks/Ska/KidGateCheck.lean` (moved by track O50g, 2026-12-07)

The check on all 1,076 raw straights and after the model's structural loop (`summary`, `readSum`, `forkGate`; 185 s of the file's 204 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidGateCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck Formalization.Sweep

namespace Formalization.SkaModel.KidGateCheck.Sweeps

def sweepsKG : List (IO Bool) := [
  sweep "summary, raw" (· == ·) (fun _ => tally 8 (data.map fun c => (c.idx, summary c.nargs (unmug c.blks))))
    (1076, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (446, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]), (0, []), (5, [549, 954]), (0, [])]),
  sweep "summary, after the structural loop" (· == ·) (fun _ => tally 8 (data.map fun c => (c.idx, match structOut (unmug c.blks) with
      | some l' => summary c.nargs l'
      | none => [1, 1, 1, 1, 1, 1, 1, 1])))
    (1076, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (378, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]),
      (256, [154, 165, 470, 549, 727, 954]), (50, [154, 165, 470, 549, 591, 727, 954]), (0, [])]),
  sweep "readSum, raw" (· == ·) (fun _ => tally 4 (data.map fun c => (c.idx, readSum (unmug c.blks))))
    (1076, [(446, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]), (399, [96, 100, 116, 141, 154, 165, 242, 332, 397, 470, 502, 549, 550, 591, 727, 747, 867, 954, 984]), (0, []), (0, [])]),
  sweep "forkGate, raw" (· == ·) (fun _ => (data.filter fun c => !forkGate c.nargs (unmug c.blks)).isEmpty) true,
  sweep "readSum, after the structural loop" (· == ·) (fun _ => tally 4 (data.map fun c => (c.idx, match structOut (unmug c.blks) with
      | some l' => readSum l'
      | none => [1, 1, 1, 1])))
    (1076, [(378, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]), (399, [96, 100, 116, 141, 154, 165, 242, 332, 397, 470, 502, 549, 550, 591, 727, 747, 867, 954, 984]), (295, [154, 165, 470, 549, 727, 954]), (0, [])])]

end Formalization.SkaModel.KidGateCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidGateCheck.Sweeps.sweepsKG
