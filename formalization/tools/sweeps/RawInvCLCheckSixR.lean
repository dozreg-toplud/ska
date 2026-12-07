import checks.Sweep
import checks.Ska.RawInvCLCheckSixR

/-!
# The full sweep of `checks/Ska/RawInvCLCheckSixR.lean` (moved by track T5, 2026-12-07)

The fork path: track C's `sixes` (the first 49, `csxS2`) under the 60 flat goals with bonds
(`csxGoalsL`), every rank: the same expression compared with the same value as the guard at `bea76ba6`
(90 s of the file's 94 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawInvCLCheckSixR.lean
-/

namespace Formalization.SkaModel.Raw
open Nock Opt Comp Lazy Formalization.Sweep

def sweepsSixR : List (IO Bool) := [
  sweep "ksrTally (fun _ _ => true) csxS2 csxGoalsL (33 modes)" (· == ·)
    (fun _ => ksrTally (fun _ _ => true) csxS2 csxGoalsL
      [20, 70, 71, 75, 76, 120, 170, 171, 175, 176, 280, 281, 282, 300, 301, 302, 310, 311, 312,
     72, 73, 74, 90, 91, 92, 172, 173, 283, 284, 327, 328, 332, 333])
    (2940, 0, 1192, 0, [(310, 416), (311, 1332), (312, 1748), (72, 580), (73, 101), (90, 1624), (91, 1748),
      (92, 1748), (172, 1748), (173, 101), (283, 416), (284, 1748), (327, 208), (328, 208), (332, 208), (333, 208)])]

end Formalization.SkaModel.Raw

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.sweepsSixR
