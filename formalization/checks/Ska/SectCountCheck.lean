import checks.Ska.SectCountRun

/-! # `+sect`'s run facts EXECUTED on both sides, with the calculus' goal stack: the guards (tracks U6 to U11)

The harness (`runS`, the hook `hookC`, the wrapper `WC`, the tallies) and its description are in
`checks/Ska/SectCountRun.lean` (split off by track U12; this file was 87 s); the n-ary guards (every 8th record,
`enumC`) are in `checks/Ska/SectCountNary.lean`, track U12's in `checks/Ska/SectCondFamCheck.lean`. -/

open Formalization.SkaModel.Raw.SectCountCheck

-- THE CHECKS.  Per table list / corpus set: `(runs, the copy agrees, the copy at the mask answers)`.
-- Unary, every run: the run facts at every sub-run (`RunCond`, entries, `BodyKeep`, `RunCondV`) and the
-- count's clauses, `DISectCond`, no drop at every `+sect`.  NOTHING FAILS.
#guard [64 + 128 + 256 + 2048 + 16384, 1 + 2 + 4 + 16 + 512 + 8192, 1024].map tallyU ==
  List.replicate 3 [(105, 105, 105), (241, 241, 241)]
-- Not vacuous: 14 + 14 runs reach a `+sect` with the antecedent, at 0 + 5 the stack beyond the branches
-- holds a register.
#guard [8, 32].map tallyU == [[(105, 105, 91), (241, 241, 227)], [(105, 105, 105), (241, 241, 236)]]

-- Track U10, the writers' clause of a run family over the calculus' stack (`4096`, `pendB`): at a `+sect` of a
-- `+fork` path, no proxy of the test's register is new to an enclosing branch run while that register is defined
-- nowhere and in no tree of the stack.  Unary: never fails.  N-ary, every 8th record: FAILS at 3 of the 50
-- witnesses.  Whole (`scratch-2026-12-07/track-u2/u10/PendAll.lean`, `PendIdx.lean`): the registered corpus
-- never fails (257 + 171 + 55 + 18); 24 of `MeanForkCheck`'s 396 witnesses fail, EXACTLY the 24 where `RunCond`
-- (`64`) fails.
#guard [4096].map tallyU == [[(105, 105, 105), (241, 241, 241)]]
-- Track U11, aim 0a (U10 7.4): the reach clause of a run family (`16384`, `mainLineB`): every definition a lazy block
-- outside the region reads through a proxy new to a sub-run sits at a label the sub-run made ON ITS MAIN LINE
-- (reached from the result's start, reaching the goal's target) that no entry of the goal's tree reaches; in the
-- NOTHING FAILS guards above, at EVERY sub-run (not only `%6` branch runs).  Not vacuous (`32768`): unary never
-- (no sub-run puts such an entry); n-ary, every 8th record, 3 + 3 runs.  Whole (`scratch-2026-12-07/track-u2/u11/
-- T0w.lean`, `t0w.log`): the clause never fails (257 + 171 + 55 + 18 records, 396 witnesses); not vacuous at
-- 0 + 9 + 2 + 0 + 24 runs, the 24 witnesses EXACTLY those where `RunCond` fails.
#guard [32768].map tallyU == [[(105, 105, 105), (241, 241, 241)]]
