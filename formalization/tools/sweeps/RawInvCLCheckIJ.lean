import checks.Sweep
import checks.Ska.RawInvCLCheckIJ

/-!
# The full sweeps of `checks/Ska/RawInvCLCheckIJ.lean` (moved by track T5, 2026-12-07)

The pair `I` / `J` at every sub-run of the 2,856 runs of `PlainN` under the four goals and the three goals
with keys (0 failures), and the bite of the wrapper (an empty `cond` asked at every sub-run fails on 2,832
runs under the bond goal and 290 under `%done`): the same expressions compared with the same values as the
guards at `bea76ba6` (197 s of the file's 199 s).  Run from `formalization/` (in no library; `checks`
built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvCLCheckIJ.lean
-/

namespace Formalization.SkaModel.Raw
open Nock Opt Comp Lazy Formalization.Sweep

def sweepsIJ : List (IO Bool) := [
  sweep "badIJ [] at %done, goalY, goalP, goalB" (· == ·)
    (fun _ => (badIJ [] CGoalL.done gen0, badIJ [] goalY gY, badIJ [] goalP gP, badIJ [] goalB gB)) (0, 0, 0, 0),
  sweep "badIJ with keys at goalY, goalB, goalP" (· == ·)
    (fun _ => (badIJ [(1, [1])] goalY gY, badIJ [(1, [0])] goalB gB, badIJ [(1, [1]), (2, [0])] goalP gP)) (0, 0, 0),
  sweep "the wrapper bites: an empty cond at every sub-run, under goalB and %done" (· == ·)
    (fun _ => ((plainCX.filter fun nm => !checkIJX (fun g => (condKeys g).isEmpty) goalB gB nm).length,
      (plainCX.filter fun nm => !checkIJX (fun g => (condKeys g).isEmpty) CGoalL.done gen0 nm).length)) (2832, 290)]

end Formalization.SkaModel.Raw

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.sweepsIJ
