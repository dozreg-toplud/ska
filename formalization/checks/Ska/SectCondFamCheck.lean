import checks.Ska.SectCountRun

/-! # Track U12: the author's dominance at `+sect` and `CondFam`'s clause at intermediate states (TEST ONLY)

On the harness of `checks/Ska/SectCountRun.lean` (`runS` with the calculus' goal stack, now with the context list
`Cx` of the enclosing runs and of the `+fork`s whose branches are being compiled):
* (aim 0 i, the hook, bits `65536 * m`, `domB`) the DOMINANCE form of the comment above `+$  cond`: at every
  `+sect`, an entry a branch made whose tag lacks the region head (so `+sect` threads its definition `df` into the
  join) has `df` available at the branch's jump into the join: `1` defined in a block on EVERY path from the
  branch's start to that jump; `2` a register of the root of the branch's result tree (needed at the branch's
  start, so defined before it); `4` of the root of a tree of the stack beyond the branches; `16` fails where such
  an entry exists.
* (aim 0 ii, the wrapper, bits `2097152 * (16 + m)`, `famB`) `CondFam`'s clause (`Ska/CondFam.lean`) at the start
  and the end of EVERY sub-run, against EVERY enclosing run (at that run's own stack, `relSt`): an entry changed
  since the run's start whose tag lacks the run's region head has its definition pending (the test register of a
  `+fork` inside the run whose branches are being compiled) or at a label the run made, defined there or a
  register of a node of the run's stack's trees there, with (`1`) no entry of the run's goal tree reaching it;
  `2` fails where such an entry exists; `4` drops the pending case.

RESULT.  Whole (every record, `scratch-2026-12-07/track-u2/u12/T0w.lean`, `t0w.log`, 145 s), n-ary (the registered
corpus 257 + 171 + 55 + 18 and `MeanForkCheck`'s 396 witnesses):
* the dominance form (`1 + 2`) holds at every `+sect`; it is not vacuous at 0 + 9 + 2 + 0 + 24 runs; the strict
  form (`1`, defined in a block on every path) holds at the 9 + 2 corpus runs and FAILS at exactly the 24 witnesses
  (where `RunCond` fails, U6): there `df` is the root register of the branch's result tree, defined in no block
  yet but needed at the branch's start; the root of a tree beyond the branches (`4`) never helps;
* `CondFam`'s clause with the reach part (`16 + 1`) holds at every sub-run's start and end against every enclosing
  run; it is not vacuous at 0 + 9 + 2 + 0 + 24 runs; the pending case is needed at exactly the 24 witnesses.
Unary (`UnaryEndCheck`'s 105 + 241 runs) and `enumC`: both vacuous (no branch puts such an entry). -/

open Formalization.SkaModel.Raw.SectCountCheck

-- (i) N-ary, every 8th record: `(runs, the copy agrees, the copy at the mask answers)`; not vacuous at 3 + 3 runs,
-- the strict form fails at the 3 witnesses, the dominance form holds everywhere.
#guard [65536 * 16, 65536 * 1, 65536 * (1 + 2)].map (tallyN 8) ==
  [[(33, 33, 33), (22, 22, 19), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)]]
-- (ii) N-ary, every 8th record: not vacuous at 3 + 3 runs, the clause holds everywhere, the pending case needed at
-- the 3 witnesses.
#guard [2097152 * (16 + 2), 2097152 * (16 + 1), 2097152 * (16 + 1 + 4)].map (tallyN 8) ==
  [[(33, 33, 33), (22, 22, 19), (7, 7, 7), (3, 3, 3), (50, 50, 47)],
   [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)],
   [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 47)]]
-- Unary and `enumC`: both vacuous.
#guard [65536 * 16, 2097152 * (16 + 2)].map tallyU == List.replicate 2 [(105, 105, 105), (241, 241, 241)]
#guard [65536 * 16, 2097152 * (16 + 2)].map tallyC == List.replicate 2 [(256, 256, 256), (256, 256, 256)]
-- (ii) at ANY region head (`8`: one no tag holds, as `CondStepOpen` asks the family): not vacuous at 2 + 12 + 4 + 3 + 45
-- n-ary and 9 + 13 unary runs; the clause holds everywhere.
#guard [2097152 * (16 + 8 + 2), 2097152 * (16 + 8 + 1)].map (tallyN 8) ==
  [[(33, 33, 31), (22, 22, 10), (7, 7, 3), (3, 3, 0), (50, 50, 5)], [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)]]
#guard [2097152 * (16 + 8 + 2), 2097152 * (16 + 8 + 1)].map tallyU ==
  [[(105, 105, 96), (241, 241, 228)], [(105, 105, 105), (241, 241, 241)]]
