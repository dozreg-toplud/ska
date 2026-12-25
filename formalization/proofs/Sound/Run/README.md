# `Sound/Run`: the blocks that `+run` emits compute what the nomm computes

This page continues step 3 of section 5 of [`Top/README.md`](../../Top/README.md): "the blocks emitted for a
nomm, started with the parts of the subject that the need names, compute what the nomm computes". Here is how
that sentence is made exact and how the induction goes. "What the nomm computes" is the run of the nomm as a
program, in which a direct call runs the callee's nomm ([`Sound/README.md`](../README.md), point 4).

## 1. What is proved

1. The law of `$` of `+run`. Let `$` compile the nomm `nomm` toward the goal `goal` and return `nex`. Then the
   blocks, entered at `then.nex` with the need `laz.nex` met for a subject, first compute `nomm` on that
   subject and then go on as `goal` says with the product. Where `nomm` crashes or blocks, the blocks do the
   same, with the same trace. The law at the goal `%done` is `cls_lawRUNSP_done` for `mono` `|` and
   `all_lawRUN_H_done` for `mono` `&`, both in `RunClose.lean`.
2. `+soft-done` writes the blocks of the soft calls that `+run` only recorded, and the code computes the same
   afterwards. This is `soft_done_rec` in `RunSoftRecord.lean`.
3. The blocks that `+run` emits have the shape that `+optimize` relies on. For example a register is written
   at one place, and a `%hed` of a register stands behind a `%cel` of it. These facts take no premise about a
   run.

## 2. Why it is true

1. **Open code runs under requests.** While `+run` works, the code is open: the registers of the need that
   `$` returns are read by the blocks and written by none. So a run of open code takes a list of requests. A
   request says "on entry to block `o` the registers of this need receive the parts of the noun `v`". For
   example the need `[[%none ~] [%this 0v5] [%none ~]]` at block `0w7` and the noun `[1 2 3]` give "on entry
   to `0w7` the register `0v5` receives 2". The atom 4 has no such part, and then the run crashes at that
   point. The finished code does the same there, because it fetches the part with a `%hed` or `%tal` behind a `%cel`.
2. **The law is an equation of two runs.** The left side runs the new state from `then.nex` under the
   requests of `laz.nex` for the subject. The right side runs the nomm. If that gives a product `v`, it goes
   on in the OLD state as the goal says: `%done` returns `v`, `[%pick z o]` runs from `z` when `v` is 0 and
   from `o` when it is 1, and `[%next laz then]` runs from `then.goal` under the requests of `laz.goal` for
   `v`. For example `[%0 6]` toward `[%next [[%this 0v5] ~] ~ 0w7]` emits nothing (line 4018) and returns the
   need of point 1 at `0w7`. Both sides are then "enter `0w7` with `+6` of the subject in `0v5`, or crash".
3. **The induction follows `$`.** The case `[%7 p q]` is two lines (4338, 4339): compile `q` toward the goal,
   then `p` toward what that returned. The law of `p` says that the new code computes `p` and then runs from
   `then` of `q` with the need of `q` met for the product. The law of `q` says that this run computes `q` on
   that product and then does what the goal says. The run of the nomm `[%7 p q]` is the same two steps.
4. **Each call of `$` also reports what it left alone.** In the case above the law of `q` was proved before
   the blocks of `p` existed. It still holds afterwards because each call reports with its equation that
   every old block is unchanged, except a block that holds an entry of the goal's need. Each call also
   reports that no block writes the registers of the need returned, and that the counters `re-gen` and
   `bo-gen` only grow, so a fresh register is fresh.
5. **Needs of other nouns ride along.** In `[p q]` the code of `q` is compiled first, and `+copy` carries its
   need of the subject across the code of `p`. So the law is stated with a list of such needs of other
   nouns. They are honoured at `then.nex` on the left and at the target of the goal on the right. This is
   what lets the laws of two calls of `$` be joined.
6. **Each arm that `$` calls has a law of the same kind.** `+copy`: the one merged need at the new block does
   what the two needs of the same noun did at the old target. `+split`: the need of a cell does what the
   needs of its head and tail did. `+into`: the need of an edited noun does what the needs of the noun and of
   the new part did. `+kerf`: a run from the new block with the noun in one register is the run from the old
   block under the request for that noun. `+sect` with `+fork-sure`: the start of a branch with the need of
   the fork is the end of that branch with its own need.
7. **`%lax`.** A part `[%lax g r h t]` of a need comes whole in `r` with `g` 0, or in parts with `g` 1, and the
   maker of the noun chooses (line 2918). So a request records the choice for each flag register, and the law
   reads "for every choice on one side there is a choice on the other". `+lerf` and `+meet` have their laws in
   this form.
8. **Calls.** A direct call emits a call op that passes the parts that `(callee-need b)` names. The law does
   not run the callee's code. It takes whoever answers the call ops, as the contract does, and assumes that a
   call of `b` is answered as the nomm of `b` runs, for the runs that end below a fuel. The law also assumes
   what the case `%2` reads of its callee. For example `pure` lets `+run` drop a call whose product is not
   used, so a `pure` callee must not crash. `proofs/Sound/Compile` proves these of every compile of a poke.
9. **`%mean` frames.** Where the nomm's run pushes `[%mean trap]`, the code pushes a constant (`%hcp`), or the
   bell of the trap's arm with its arguments (`%hmp`), or a trap that `+soft-cons` rebuilt (line 4390 and
   below). So two traces are compared frame by frame with the content of a `%mean` frame left open. How much
   is left open is a parameter of the laws. The contract takes them at "both frames print the same tank".
10. **Soft calls.** A soft call (`$soft-call`, line 3097) is a direct call whose callee takes parts that the
    call site does not know to be there. `+run` records it in `soft.gen`, and `+soft-emit` writes its blocks
    later. So the law is stated for code with calls still recorded. At the block of a recorded call the run
    takes the nouns apart, with a crash for a part that the callee reads first thing and a try for any other
    part. When a try has failed, it calls the callee by subject on the rebuilt subject. The induction carries
    one more thing for this: every entry of a need at a `$soft-part` (line 3124) agrees with the record of
    its call. Then `+soft-done` is a fold, and each `+soft-emit` writes blocks that do exactly these two
    steps for its call while the other calls are still recorded.
11. **The calls of the nomm's run are answered by a table.** The laws are proved with the direct and indirect
    calls of the nomm's run answered by a given table of answers. The real run of the nomm is one instance.
    The backward direction needs the other instances, because it cannot assume that the run of a callee ends
    (`proofs/Sound/Backward`). The forward direction uses the table of "`+mink` within a fixed fuel".
12. **The shape facts come from the same induction.** What a call of `$` reports besides its equation speaks
    of the blocks only. A code table enters the proof only through premises that say "for every entry of the
    table". With an empty table they hold for trivial reasons, the equation says nothing and is dropped, and
    the reports about the blocks stay. Three more facts are proved by one lemma for every arm under `+run`,
    with no reasoning that is specific to a case. A straight names only bells that the nomm or the recorded
    calls name. `+run` with `mono` `|` writes no call op by subject. `+run` does not change `mode.gen`.

## 3. Where to look

| for | open |
|---|---|
| requests and the run of open code (point 1) | `Run.lean` |
| the equation (point 2) | `LawRun.lean`, and with soft calls `RunSoft.lean`. The Lean functions of `+run` are `runLCS2` and `runLCHR` of `proofs/Model/Ska` |
| what a call reports (point 4, 5) | the heads of `RunLaw.lean` and `RunNext.lean` |
| a first case to read | `RunOne.lean` (`[%1 k]`), then `RunSeven.lean` |
| the other cases of `$` | one group of files for each case: `RunCons*.lean`, `RunZero.lean`, `RunTwo.lean`, `RunCall*.lean`, `RunBorn*.lean` (a soft call), `RunMono*.lean`, `RunSix*.lean`, `RunTen*.lean`, `RunHint*.lean`, `RunMean*.lean`, `RunSpy.lean` |
| the laws of the arms (point 6, 7) | `RunKern.lean`, `RunCopyLaw.lean`, `RunSplit.lean`, `RunInto.lean`, `RunJoin.lean`, `RunLerf.lean`, `RunMeet*.lean`. A name that ends in `Soft` is the same law for a need with entries of soft calls |
| the induction and the main theorems | `RunClose.lean` |
| what is assumed of whoever answers the calls (point 8, 9) | `OracleAt.lean` |
| point 10 | `RunSoftEmit*.lean` (one `+soft-emit`), `RunSoftDone.lean` and `RunSoftRecord.lean` (the fold) |
| point 11 | `proofs/Model/Ska/NommA.lean`, `RunRef.lean` |
| point 12 | `RunEmptyTable.lean`, `RunOnce*.lean`, `RunVw*.lean` and `RunViewTop.lean` (single assignment), `BellsWalk.lean`, `NoSubWalk.lean`, `DropWalk.lean` |
| the statement that `+optimize` reads | `proofs/Total/WalkGivesOptimizerInput.lean` |
