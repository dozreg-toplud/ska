# `Total`: a `%full` poke returns

This page continues sections 3 and 4 of [`Top/README.md`](../Top/README.md). That sketch names the arms of the
`%full` branch of `+poke` and says that no arm crashes and every loop ends. Here is why, arm by arm.

## 1. What is proved

1. A `[%full sub fol]` poke whose `fol` is a cell returns, from every state that the compiler reaches. This is
   `Halts` of `core/Statement.lean`. A `[%dire b mono]` poke returns at every bell that has code.
2. The state has an invariant that holds of the empty state and that `%full`, `%fast` and `%dire` keep.
3. "What is compiled holds" (line 11143): the need that a `%dire` would answer with for a bell is the same
   after every later poke. The shape in which a bell returns its product is the same after every later
   `%full` and `%dire` poke.

The main theorem is `fullAnswersI` in `DirePoke.lean`. It speaks about the Lean function of `+poke`, in which a
crash and a loop that does not end are the same thing: no result.

## 2. Why it is true

1. **The code table is closed.** After `+ska-poke` every `got:by` on `code.long-ska` is safe. A bell with code
   calls only bells with code, the formula of every bell is a cell, and an old bell keeps its entry. No sock of
   a bell claims a cell where it knows an atom, which is what `+fold-dark` asserts inside `+mean-konst`.
2. **The loops of the scan each use something up.** `fol-loop` goes into the parts of the formula. A `%he`
   turn of `resolve` cuts the subject sock down by `+msg-sock`: the size of the cape plus the number of its `&`
   leaves falls. For example `a = [[& |] [5 ~]]` and `b = &+[5 6]` give `|+~`. The pass loop at the root of a
   component repeats only while `less-code` grew inside the cape of `bus` or the product lost knowledge. The
   queue of `+held-graph` ends because a turn that changes the map gives a bell its first entry or cuts an
   entry by `+cut-held`, and a cut entry has fewer `&`, or as many `&` and fewer cells.
3. **The stack of functions in progress is finite.** It is the one loop with no bound known in advance. Past
   `he-threshold` frames of one formula, no earlier subject sock embeds in a new one (`+he-sock`). The formulas
   that can be called are parts of the subject and of the root formula, so the socks are trees over finitely
   many leaves, and by Kruskal's tree theorem such a sequence of trees is finite.
4. **`+run` returns, by induction on the nomm.** The induction carries the form of the goal's need that `+copy`,
   `+split`, `+into` and `+lerf` assert: every register once, no two entries at one label, no entry that asks
   nothing, no pair of two `%none`, labels below `bo-gen` and registers below `re-gen`. Every case of `+run` is
   given a need of that form and hands one back. For example at `[p q]` the need of the head waits while `q`
   is compiled toward the need of the tail. The two may share a plain label and never a soft label, because
   `+soft-split` names each half anew. `+run-shape` is the same induction.
5. **`+callee-need` answers** (line 5388). It is the one place where `+run` reads outside its own text. A hot
   jet answers with its need, and a member of the SCC answers from `map-local` or `top`. A callee outside the
   SCC is compiled on the spot by `+callee-compiled`, and that recursion ends because a call that leaves an
   SCC goes down in the order of the SCCs of `calls`. The need that comes back is a normal shape with no
   `%lax`, which is what the checks `%lax-in-a-shape` ask. `+rets-scc` (line 3999) runs in front of the
   sweeps. It goes into the SCC of a callee that has no entry in `rets.cache`, which ends for the same
   reason, and its own loop counts its turns down from 32. `+form-of` returns because its one crash is an
   edit at the axis 0, and no `%10` of a nomm has that axis. Afterwards `rets.cache` has an entry for every
   member and for every callee of a member's code, so the `got:by` of `member` and of `+callee-rets` are
   safe. Where `+compile-scc-in` finds the whole SCC cached it does not run `+rets-scc`, and the entries
   are there by point 9.
6. **The sweep loop of `+compile-scc-in` ends** (line 4395) for the reason that its comment gives (line 4309).
   The proof counts six numbers and compares them in order: the members with no shape in `map-local`, the size
   of the shapes, the members with no entry in `sure.cache`, the members whose next compile is `free`, the size
   of the entries of `sure.cache`, and the dirty members. `+msg-need-ord-kept` only takes parts of a shape
   away, and `+meet-sure` only shrinks an entry while no shape moves. So every compile of a dirty member makes
   the six numbers smaller, and a sweep with no dirty member ends the loop. `member` stores a shape only behind
   `+held-out`, which under a noun that every call site makes anew puts the parts in the place of "whole and in
   parts". The size is therefore counted on shapes with no `%both` in such a place, which is what the loop
   stores from the empty `map-local` on, and there `+held-out` of the kept shape is the old shape or a smaller
   one. For example with `hel` and `fre` both `[| |]` the stored `[this this]` met with a new `this` gives
   `both(this this)`, and `+held-out` gives `[this this]` again. The two capes come from `held.long-ska` and
   are arbitrary for the proof. When the loop has ended, the final pass finds for every member the shape
   that is stored already. The two `%may` sweeps in front of the loop are one roll over the order taken twice.
7. **`finish` returns step by step.** The loop of `+inter2-collapse` ends because a round only raises shapes by
   `+uni-need-ord`, and a shape of bounded depth rises only finitely often. At depth 1 the longest rise is
   `none`, `lax(n n)`, `lax(n t)`, `lax(t t)`, `this`, `both(n n)`, `both(n t)`, `both(t t)`. `+soft-done` is a
   fold of `+soft-emit`. The assertions of one `+soft-emit` about its recorded call hold when `+run` returns,
   and they survive the `+soft-emit` of every other call, which rewrites only the blocks that its own call
   owns. `+chase` ends because the blocks have a rank that falls along every jump.
8. **`+optimize` returns** on a straight with distinct parameters, jumps that pass as many arguments as the
   target takes, registers written once and read behind the write on every path, and no cycle of jumps. `+run`
   leaves these facts and the steps of `finish` keep them. The loops of `+optimize` end because a round of
   `+optimize-once` that reports a change removes a block, or makes a two-way end one-way, or moves a jump to
   a target of lower rank.
9. **The invariant of the state** has the clauses that the points above need. The code table is as in point 1.
   `sccs.cache` holds the real SCCs of `calls`. `nary.cache` holds an SCC wholly or not at all, and its needs
   are normal shapes with no `%lax`. `inl.cache` holds what `+inlined` computes now. A key of `nary.cache` or
   `mono.cache` has code. `rets.cache` holds an SCC wholly or not at all, a callee of a key is a key, and
   each entry is what `+rets-scc` computes from the code. A bell with a straight in `nary.cache` has an
   entry in `rets.cache`. Every cached straight has the facts of point 8, because `+compiled-mono` hands
   `+optimize` a cache hit as it is.
10. **`%dire`, and what is compiled holds.** The same walk shows that a `%dire` returns at a bell with code. At
    a bell with no code it does not, because `+compile-unary` reads the code of the bell (line 4087). Nothing
    needs that case: the interpreter sends a `%dire` only for the bell of a call op or of a `%meaf` frame of
    its own trace, and both have code. The need of a bell holds because a later poke only adds bells and
    cache entries, and the compile of an SCC reads only the needs that it asks for. This is true also of a
    bell that is not compiled yet, which is the case that takes work. The shape of a product holds for a
    simpler reason: `+rets-scc` computes it from the code of the bell's SCC and of the callees, and a
    `%full` or `%dire` poke adds code and replaces none.

## 3. Where to look

| for | open |
|---|---|
| the main theorem and the invariant (point 9) | `DirePoke.lean`, with `InstanceXRet.lean` and `OptWire.lean` |
| the pokes keep the invariant | `DireRet.lean`, `FastPoke.lean`, `RegFast*.lean` |
| point 1 | `ScanTab.lean`, `ScanGrow.lean`, `CodeCellScan.lean` |
| points 2 and 3 | `ScanLoopRet.lean`, and in `proofs/Sound/Analysis` the head of `AnaEnds.lean`, `Pass*.lean`, `HeTurn.lean`, `KruskalBT.lean` |
| point 4 | `RetBody.lean` (the statement, 50 lines), `Ret*.lean` (one case each), `Tidy.lean`, `ShapeRun.lean` |
| point 5 | `Plan.lean`, `Demand.lean`, `DrvFinal.lean`, `Bridge*.lean` |
| point 5, `+rets-scc` | `RetsDrv.lean`, `RetsInst.lean` (the order of the callees), and in `proofs/Sound/Rets`: `RetsRet.lean` (the arm returns) |
| point 6 | `SweepEnds.lean` (the measure is in prose at its head), `HeldKept.lean` (`+held-out` of the kept shape goes down), `KeptIdem.lean` (the final pass finds the stored shape) |
| `+held-graph` returns, the `%full` poke writes `held.lon` | in `proofs/Sound/Analysis`: `HeldHalt.lean`, `HeldPokeRet.lean` |
| point 7 | `Col*.lean` (`ColRank.lean` has the rank), `SoftRetFold.lean`, `SoftStep*.lean`, `FinChase.lean`, `ColDone.lean` |
| point 8, what `+run` leaves | `WalkGivesOptimizerInput.lean`, `PreOpt.lean`, `PreOptN.lean` |
| point 8, the steps of `finish` keep it | `Kerf*.lean`, `CoEmit.lean` and the other four `Co*.lean` of `+coerce-lazy`, `Pes*.lean`, `FinishMid.lean`, `CoerceMid.lean` |
| point 8, `+optimize` itself | `OptPassesTot.lean`, `Opt*.lean`, `OptCarry/` |
| point 10 | `DireRet.lean`, `NeedKeeps.lean` (the statement), `NeedKeepsI.lean` |
| point 10, the shapes | `RetsGrow.lean`, `ShapeGrow.lean`, `RetsPokeB.lean` |
| point 9, `rets.cache` | `NaryRets.lean`, `NaryRetsPoke.lean`, and in `proofs/Sound/Compile`: `FinRetsPoke.lean`, `FinCoreInv.lean` |
| `+scc-of` and the order of the SCCs | `SccOfSpec.lean`, `Scc.lean`, `Order.lean` |
| the interpreter changes the state only by pokes | `InterpKeeps.lean` |
