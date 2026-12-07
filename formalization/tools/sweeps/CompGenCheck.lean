import checks.Sweep
import checks.Ska.CompGenCheck

/-!
# The full sweeps of `checks/Ska/CompGenCheck.lean` (moved by track T5, 2026-12-07)

famA, the second sweep of famH, the semantic clause on `(sixes ++ brs)` and on the hint shapes, and the
first witness of `c:askNodup` in `all6` order: the same expressions compared with the same values as the
guards at `bea76ba6` (504 s of the file's 511 s).  Run from `formalization/` (in no library; `checks`
built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/CompGenCheck.lean
-/

namespace Formalization.SkaModel.Comp.GenCheck
open Nock Lazy SixCheck Formalization.Sweep

def sweepsGen : List (IO Bool) := [
  -- famA: no clause fails; every candidate below fails somewhere.
  sweep "famA: tallyG runP sixes (flatGoals LSXCheck.jumps statesH)" (· == ·)
    (fun _ => tallyG runP sixes (flatGoals LSXCheck.jumps statesH))
    (29400, 0, 17640, [],
      [("c:nodup", 17640), ("c:labEq", 16548), ("c:growU", 16080), ("c:frontA", 16080), ("c:flat", 29400),
       ("c:tree1", 11112)]),
  -- famH: the shapes and 49 `%6` under the goals the shapes leave.
  sweep "famH: tallyG runH (HintNest.shapes ++ sixesT) goalsH" (· == ·)
    (fun _ => tallyG runH (HintNest.shapes ++ sixesT) goalsH)
    (46860, 0, 37858, [],
      [("c:nodup", 37858), ("c:askNodup", 6390), ("c:labEq", 27256), ("c:growU", 22758), ("c:frontA", 22758),
       ("c:flat", 43469), ("c:tree1", 36254)]),
  -- The semantic clause at the top.
  sweep "semG (sixes ++ brs) gensP" (· == ·) (fun _ => semG (sixes ++ brs) gensP) (2520, 60480, 60480),
  sweep "semGH (HintNest.shapes ++ sixesT) HintNest.shapes" (· == ·)
    (fun _ => semGH (HintNest.shapes ++ sixesT) HintNest.shapes) (1562, 37488, 37488),
  -- The first witness of `c:askNodup` without hints, in `all6` order.
  sweep "wit (witness runP all6 (flatGoals [jmp0 1] [genAtH 4 4]) \"c:askNodup\")" (· == ·)
    (fun _ => wit (witness runP all6 (flatGoals [jmp0 1] [genAtH 4 4]) "c:askNodup"))
    (some ((Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 3)) (Nomm.n6 ind (Nomm.n0 2) (Nomm.n0 2))).toNoun, [],
      [7, 7, 8, 8]))]

end Formalization.SkaModel.Comp.GenCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Comp.GenCheck.sweepsGen
