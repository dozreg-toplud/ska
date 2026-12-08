import checks.Ska.SectCountRun

/-! # Track U13: `CondFam`'s clause EXECUTED after EVERY step of the run (TEST ONLY)

On the harness of `checks/Ska/SectCountRun.lean`: every step of `runS` goes through `ck` with the name of its
calculus field (`KUStepsGS`), the contexts (the enclosing runs, and a `Cx.pend rc` in front from `+fork` to its `brn`
tail, the mark `condPd` on the pending element), and the stack that field has after the step.  `stepC` (bits
`67108864 * (16 + m)`) checks there `CondFam`'s clause (`Ska/CondFam.lean`, `famB m`) against the current run and every
enclosing one, at that run's own stack (`relSt`); `m`: `1` the reach part (no entry of the run's goal tree reaches the
label), `2` fail where an entry needs a reason (not vacuous), `4` drop the pending case, `8` at a region head NO tag
holds (as `CondStepOpen` is asked: `∀ g0 rid laz0`; also at runs with no region); `67108864 * 32` leaves the step
`collapse` unchecked; `67108864 * 64` takes `+collapse-lazy-atom`'s atom register as pending (a `Cx.atom` in front)
until the step that defines it.  The wrapper's bits `2097152 * (16 + m)` (track U12) check the same clause at every sub-run's
start and end.

RESULT (whole = every record; `scratch-2026-12-07/track-u2/u13/T4.lean`, `T5.lean`, `t4.log`, `t5.log`):
* A (the region head, as `RunCondAt` uses the family; every step and every sub-run boundary): HOLDS everywhere,
  n-ary (the registered corpus 257 + 171 + 55 + 18, `MeanForkCheck`'s 396 witnesses), unary (`UnaryEndCheck`'s
  105 + 241) and `enumC` (2 x 256); not vacuous at 0 + 9 + 2 + 0 + 24 n-ary runs (never unary, never `enumC`); the
  pending case (`+fork`'s mark) needed at exactly the 24 witnesses, as at the boundaries (U12).
* D (a region head NO tag holds, and runs with no region, as `CondStepOpen` is quantified): FAILS at 18 + 42 + 12 + 6
  + 60 n-ary and 1 + 3 unary runs, ALWAYS at the step `collapse` (`+collapse-lazy-atom`): E (D with that step
  unchecked) holds everywhere.  The entry: a proxy `k ↦ (r, tag)` of the atom register `r` that `+collapse-head`
  returns (fresh at `Need.none` / a cell need, the tree's root at `Need.this r`), put in a lazy block of the goal's
  tree with that block's tag; `r` is defined in no block and is no register of a tree of the stack until the next
  step (`+forl`'s block parameter in `%3` / `%5`, the tail block's `inc` in `%4`).  At the run's own region head the
  entry is exempt (its tag holds the head, or the run has no region).  Witnesses: `MeanForkCheck.enumF` record 40
  (a run with no region at its very start, `bo = 8`, goal target `7`, the goal tree's entry `6`: proxy `5` of `4`,
  tag `[]`); `HintSoftCheck.regs` record 0 (a run in region `[0]`, `bo = 18`: proxy `11` of `10`, tag `[0]`).
  So `CondStepOpen`'s field `collapse` is FALSE at such a head, and `∀ g0 rid laz0, CondStepOpen ..` with it.
* F (D with that atom register PENDING from `+collapse-lazy-atom` until the step that defines it, `Cx.atom`, bit
  `67108864 * 64`): HOLDS everywhere at every step, both sides, `enumC` too (the reach part included).  So a ghost
  mark for the atom register (as C9w's `Pd` for `+fork`'s test register) makes the family's clause hold at every
  `rid`, as executed.
About 30 s (every 8th n-ary record). -/

open Formalization.SkaModel.Raw.SectCountCheck

/-- The masks: A the region head; D a head no tag holds; E D with `collapse` unchecked; F D with `+collapse-lazy-atom`'s
atom register pending until defined (every step and every sub-run boundary). -/
def mA : Nat := 67108864 * (16 + 1) + 2097152 * (16 + 1)
def mD : Nat := 67108864 * (16 + 8 + 1) + 2097152 * (16 + 8 + 1)
def mE : Nat := 67108864 * (32 + 16 + 8 + 1) + 2097152 * (16 + 8 + 1)
def mF : Nat := 67108864 * (64 + 16 + 8 + 1) + 2097152 * (16 + 8 + 1)

-- N-ary, every 8th record: `(runs, the copy agrees, the copy at the mask answers)`.
#guard [mA, mD, mE, mF].map (tallyN 8) ==
  [[(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)],
   [(33, 33, 31), (22, 22, 12), (7, 7, 6), (3, 3, 0), (50, 50, 42)],
   [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)],
   [(33, 33, 33), (22, 22, 22), (7, 7, 7), (3, 3, 3), (50, 50, 50)]]
-- Unary, whole.
#guard [mD, mF].map tallyU == [[(105, 105, 104), (241, 241, 238)], [(105, 105, 105), (241, 241, 241)]]
-- `enumC`, at F.
#guard tallyC mF == [(256, 256, 256), (256, 256, 256)]
