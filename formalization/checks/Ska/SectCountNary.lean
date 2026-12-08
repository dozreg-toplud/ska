import checks.Ska.SectCountRun

/-! # `+sect`'s run facts EXECUTED with the calculus' goal stack: the n-ary guards (every 8th record, `enumC`; tracks U6 to U11)

Split off `checks/Ska/SectCountCheck.lean` by track U12 (that file was 87 s); the harness is
`checks/Ska/SectCountRun.lean`. -/

open Formalization.SkaModel.Raw.SectCountCheck

-- Per corpus set: `(runs, the copy agrees, the copy at the mask answers)`.
-- N-ary, every 8th record: `BodyKeep`, `RunCondV`, the count's clauses, `DISectCond`, no drop.  NOTHING FAILS.
#guard [256 + 2048 + 16384, 1 + 2 + 4 + 16 + 512 + 8192].map (tallyN 8) ==
  List.replicate 2 [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)]
-- `RunCond` FAILS at 3 of these 50 witnesses (104, 184, 256 of the 396); `+sect` threads at 3 + 3 runs;
-- 10 + 12 + 4 + 3 + 44 runs reach a `+sect` with the antecedent.
#guard [64, 1024, 8].map (tallyN 8) ==
  [[(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 33), (22, 22, 19), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 23), (22, 22, 10), (7, 7, 3), (3, 3, 0), (50, 50, 6)]]
-- Track U10, the writers' clause (`4096`, `pendB`; see `SectCountCheck.lean`): FAILS at 3 of the 50 witnesses.
#guard [4096].map (tallyN 8) == [[(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 47)]]
-- Track U11, aim 0a, the reach clause not vacuous (`32768`; see `SectCountCheck.lean`): 3 + 3 runs.
#guard [32768].map (tallyN 8) == [[(33, 33, 33), (22, 22, 19), (7, 7, 7), (3, 3, 3), (50, 50, 47)]]
-- Track U11, aim 0b (C9w 7.2's caveat): at a rider of an outer `%pick` goal (`enumC`), `DISectCount`'s old
-- uniqueness (`4`) FAILS at 192 of 256 runs (both `+sound`s): the tail's root register at both targets of the
-- `%pick`; its restatement (`8192`: two labels only below the arm's start) and the other clauses hold at all.
-- Every run reaches a `+sect` with the antecedent (`8`) and a register beyond the branches (`32`); none threads
-- a definition (`1024`); the reach clause holds and is vacuous there (`16384`, `32768`).
#guard [0, 4, 1 + 2 + 16 + 512 + 8192, 8, 32, 1024, 16384, 32768].map tallyC ==
  [[(256, 256, 256), (256, 256, 256)], [(256, 256, 64), (256, 256, 64)], [(256, 256, 256), (256, 256, 256)],
   [(256, 256, 0), (256, 256, 0)], [(256, 256, 0), (256, 256, 0)], [(256, 256, 256), (256, 256, 256)],
   [(256, 256, 256), (256, 256, 256)], [(256, 256, 256), (256, 256, 256)]]
