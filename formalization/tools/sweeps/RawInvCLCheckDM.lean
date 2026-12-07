import checks.Sweep
import checks.Ska.RawInvCLCheckDM

/-!
# The full sweeps of `checks/Ska/RawInvCLCheckDM.lean` (moved by track T5, 2026-12-07)

Every clause at every sub-run of the 5,742 nomms `kdcNSd` (direct calls, no `%6`) under `%done`,
`goalY`, `goalP`, `goalB`, with `envD` and `envDP`, and on `PlainN` (`plainCX`) with `envD`: 0 failures.
The same expressions compared with the same values as the guards at `bea76ba6` (776 s of the file's
784 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvCLCheckDM.lean
-/

namespace Formalization.SkaModel.Raw
open Nock Opt Comp Lazy Formalization.Sweep

def sweepsDM : List (IO Bool) := [
  sweep "kdcBad kdcAll: %done at gen0, goalY at gY, on kdcNSd" (· == ·)
    (fun _ => (kdcBad kdcAll CGoalL.done gen0 kdcNSd, kdcBad kdcAll goalY gY kdcNSd)) (0, 0),
  sweep "kdcBad kdcAll: goalP at gP, goalB at gB, on kdcNSd" (· == ·)
    (fun _ => (kdcBad kdcAll goalP gP kdcNSd, kdcBad kdcAll goalB gB kdcNSd)) (0, 0),
  sweep "kdcBad kdcAll: %done at gen0, goalB at gB, on plainCX" (· == ·)
    (fun _ => (kdcBad kdcAll CGoalL.done gen0 plainCX, kdcBad kdcAll goalB gB plainCX)) (0, 0),
  sweep "kdcBadE envDP kdcAll: %done at gen0, goalY at gY, on kdcNSd" (· == ·)
    (fun _ => (kdcBadE envDP kdcAll CGoalL.done gen0 kdcNSd, kdcBadE envDP kdcAll goalY gY kdcNSd)) (0, 0),
  sweep "kdcBadE envDP kdcAll: goalP at gP, goalB at gB, on kdcNSd" (· == ·)
    (fun _ => (kdcBadE envDP kdcAll goalP gP kdcNSd, kdcBadE envDP kdcAll goalB gB kdcNSd)) (0, 0)]

end Formalization.SkaModel.Raw

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.sweepsDM
