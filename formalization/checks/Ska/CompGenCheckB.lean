import checks.Sweep
import checks.Ska.CompGenCheck

/-!
# `RunOKG`: the larger families of the check

README Gaps 12.39.  `famB` (`all6`, a `%6` in every position, under the 30
flat goals: 154,350 runs) and `famC` (the 245 `%6` and the 7 branches under
the 300 goals that runs of `gensP` leave: forked, wrapped, with entries,
repeated labels: 75,600 runs).  No clause of `oneG` fails.  The full
sweeps are in `tools/sweeps/CompGenCheckB.lean`; slices are kept here.
-/

namespace Formalization
namespace SkaModel
namespace Comp
namespace GenCheck

open Nock Lazy SixCheck

-- The full sweeps (famB: `tallyG runP all6 (flatGoals [jmp0 1] [genAtH 4 4])`, 154,350 runs, 440 s; famC:
-- `tallyG runP (sixes ++ brs) goalsP`, 75,600 runs, 748 s; no clause fails in either) are in
-- `tools/sweeps/CompGenCheckB.lean` (track T5, 2026-12-07; last run: all same).  Kept here: every 100th
-- nomm of `all6` under the 30 flat goals, and the 252 nomms under every 100th goal of `goalsP`.
#guard tallyG runP (Sweep.stride 100 all6) (flatGoals [jmp0 1] [genAtH 4 4]) == (1560, 0, 1016, [],
  [("c:nodup", 1016), ("c:askNodup", 86), ("c:labEq", 958), ("c:growU", 384), ("c:frontA", 384), ("c:flat", 1526),
   ("c:tree1", 512)])

#guard tallyG runP (sixes ++ brs) (Sweep.stride 100 goalsP) == (756, 0, 473, [],
  [("c:nodup", 473), ("c:askNodup", 8), ("c:labEq", 464), ("c:growU", 560), ("c:frontA", 560), ("c:flat", 743),
   ("c:tree1", 482)])

end GenCheck
end Comp
end SkaModel
end Formalization
