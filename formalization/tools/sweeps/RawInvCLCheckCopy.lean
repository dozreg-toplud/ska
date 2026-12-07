import checks.Sweep
import checks.Ska.RawInvCLCheckCopy

/-!
# The full sweeps of `checks/Ska/RawInvCLCheckCopy.lean` (moved by track T5, 2026-12-07)

Every copy of every run of the 2,856 of `PlainN` meets the spec under the four goals and the three goals with
keys, and the two mutations (without the result's kills it fails on 2849, 2849, 2847, 2849 runs; the live
registers at `s2` still pass): the same expressions compared with the same values as the guards at
`bea76ba6` (161 s of the file's 162 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvCLCheckCopy.lean
-/

namespace Formalization.SkaModel.Raw
open Nock Opt Comp Lazy Formalization.Sweep

def sweepsCopy : List (IO Bool) := [
  sweep "badCopy 0 [] at %done, goalY, goalP, goalB" (· == ·)
    (fun _ => (badCopy 0 [] CGoalL.done gen0, badCopy 0 [] goalY gY, badCopy 0 [] goalP gP, badCopy 0 [] goalB gB))
    (0, 0, 0, 0),
  sweep "badCopy 0 with keys at goalY, goalB, goalP" (· == ·)
    (fun _ => (badCopy 0 [(1, [1])] goalY gY, badCopy 0 [(1, [0])] goalB gB, badCopy 0 [(1, [1]), (2, [0])] goalP gP))
    (0, 0, 0),
  sweep "mutation 1 (no result kills): badCopy 1 [] at the four goals" (· == ·)
    (fun _ => (badCopy 1 [] CGoalL.done gen0, badCopy 1 [] goalY gY, badCopy 1 [] goalP gP, badCopy 1 [] goalB gB))
    (2849, 2849, 2847, 2849),
  sweep "mutation 2 (live at s2): badCopy 2 [] at the four goals" (· == ·)
    (fun _ => (badCopy 2 [] CGoalL.done gen0, badCopy 2 [] goalY gY, badCopy 2 [] goalP gP, badCopy 2 [] goalB gB))
    (0, 0, 0, 0)]

end Formalization.SkaModel.Raw

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.sweepsCopy
