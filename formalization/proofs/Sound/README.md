# `Sound`: the code that a poke answers with computes what `+mink` computes

This page continues sections 5 and 6 of [`Top/README.md`](../Top/README.md). That sketch states the contract of
a bell, names the five steps from the formula to the optimized straight, and says how the backward direction
follows from the forward one. Here are the points that the sketch passes over. The subdirectories follow the
Hoon: `Analysis`, `Run`, `Compile` (the forward direction), `Backward`, `Optimizer`, `Interpreter`. `Run` has
a page of its own, [`Run/README.md`](Run/README.md).

## 1. What is proved

1. Every straight that a `%full` or a `%dire` poke answers with satisfies the contract of its bell, and the
   state after the poke again holds only such straights. This is `soundOptC` in `MainTheorem.lean`. It starts
   from a poke that returned. That a poke returns is proved in `proofs/Total`.
2. So `+eval-top` returns a tone exactly when `+mink` does, and `+eval-mook` prints its trace as `+mook` prints
   the trace of `+mink`. These are `top_of_nock`, `nock_of_top`, `run_of_mock` and `mock_of_run` in
   `Interpreter/Statements.lean`: `NockEquivalence` and `MockEquivalence` of `core/Statement.lean`, said of the
   Lean functions.

## 2. Why it is true

1. **The contract is stated against whoever answers the call ops.** A straight holds call ops and `%nok`, and
   `+eval-blob` answers them by compiling and running the callee. The contract does not mention the
   interpreter. It takes anybody who answers calls, whom the proof names the oracle. Forward: if the oracle is
   right about every call that `+mink` finishes with less than `n` fuel, and `+mink` returns on `[sub fol]`
   with `n` fuel, then the code returns a tone that agrees. Backward: if every answer of the oracle is an
   answer of `+mink`, and the code returns, then `+mink` returns a tone that agrees. The interpreter is then
   its own oracle. It is right about a call because the straight of the callee satisfies the same contract
   at a smaller fuel.
2. **The needs must hold.** A straight was compiled against the needs of its callees: a call op passes the
   parts of the subject that the callee's need names. So the contract is stated against a table of needs, and
   "what is compiled holds" (line 10176) lets an old straight keep its contract over every later poke. The
   invariant of the state says that every entry of `nary.cache` and `mono.cache` satisfies the contract. A
   poke answers with such an entry or with one that it has just made.
3. **Calls by subject get one step more.** Where the shape of a function is wider than its code wants,
   `+coerce-soft` makes the entry try the parts of its arguments. Where an argument is not a cell, the entry
   makes the function's subject of the registers it was entered with (`+soft-cons`) and calls the function's
   own bell by subject. No Nock step lies between the entry and that call, so `+mink` has used no fuel yet,
   and the oracle has to be right at the fuel of the whole run. A formula under `%bare` is the same case:
   its nomm is one indirect call of the formula itself, and `+eval-top` hands such a formula to `+mink` at
   once.
4. **The nomm is a right annotation of the formula.** The invariant of `code.long-ska` has one rule for each
   thing that `fol-loop` does to a formula. For example a `[2 p q]` may become a direct call of the bell `bl`
   when, on every subject that fits the caller's sock, the product of `p` fits the sock of `bl` and the
   product of `q` is the formula of `bl`. Under this invariant the nomm, run as a program in which a direct
   call runs the callee's nomm, returns what `+mink` returns on the formula. The two tones are equal here,
   `%mean` frames included. The proof is an induction on the run (`nomm_agree`).
5. **Where the annotation comes from.** `fol-loop` is right when the table of its callees is right. A guess
   made inside a cycle is right once `+analyze` has converged, because then the table is right about its own
   call sites. `+know` keeps the annotation and writes into the info of each direct call the sock `a` that it
   has of the callee's subject. That sock holds in the strict reading, in which every cell of the cape is a
   claim, also `[| |]`. For example the atom `7` fits the sock `[[| |] 0 0]` in the usual reading and not in
   the strict one. `+cell-sound` reads `a` strictly when it decides whether a call is soft.
6. **The formula part of a direct call may be dropped.** The code of a direct call does not run `q`, and
   `+inlined` drops it. This is right because `+safe-fol-fol` lets it happen only where `q` returns on every
   subject of the call. The case `[%0 @]  !=(0 p.nomm)` of `+safe-fol-fol` is needed for that. Without it the
   formula `[2 [[1 1] [0 3]] [1 g]]` with `g = [2 [0 1] 6 [0 2] [1 0 3] 0 0]` compiles to code that returns
   7 where `+mink` crashes.
7. **What the case `%2` of `+run` reads is right.** A callee with `pure` set gives a product where it returns.
   A subject that is an atom where `+callee-sure` has a cell crashes the callee at once. The need that a
   member read for a callee during the sweeps is the need in the final table, because the final pass of
   `+compile-scc-in` finds the shapes of the last sweep. That last fact is proved by walking `+run-shape` and
   `+run` side by side. The constant of `+mean-konst` is the product of the trap's arm.
8. **Each step of `finish` has a law.** The law says that the code after the step, started from registers,
   does what the code before the step does. After `+coerce-lazy` the registers hold the parts of the subject
   by the final need. After `+bake-need` and the `%imm` loads a baked register holds the data of the sock.
   `+soft-done` changes nothing that a run can see. After `+coerce-soft` the straight either passes its tries
   or does nothing but the call of point 3. `+to-straight` with `+chase` is one renaming of registers.
9. **A rebuilt subject is as good as the original.** `+soft-cons` makes the subject of a callee from the
   registers of its need, and puts what the callee's bell knows where the need has nothing. So the proof
   needs this: two subjects that fit a bell and agree at its need give the same tone of `+mink` at the same
   fuel, up to `%mean` frames that print alike. It is true because the need of a bell covers every part of
   the subject that its code reads. The proof records what one run of `+run-shape` asks of the subject at
   each node of the nomm.
10. **The backward direction.** The law of `+run` is proved in a form in which the calls of the nomm's run are
    answered by a given table. Take the real answers and fill every missing one in two ways: once with a
    crash, and a failing scry with `[~ ~]`, and once with a block, and a failing scry with `~`. Both filled
    runs return. A run of the code that returned keeps its tone when more calls are answered, so the forward
    law applies twice, and the tone would be a crash and a block at once if an answer had been missing. This
    needs the facts of the analysis in a form that does not assume that a run ends. For example a `pure`
    callee returns, where the forward direction needed only that it does not crash when it returns.
11. **`+optimize` changes nothing that a run can see.** The straight after the passes returns the same tone,
    the same trace and the same state as the straight before them. This holds on every entry on which each
    read of a register finds a value and no op that `+remove-dead-code` may drop crashes. For example a `%hed`
    finds a cell because a `%cel` of its register stands in front. These are facts about the output of
    `+run`, carried through `finish`. `+trim-trace-hints` asks nothing: it pairs the pushes and the pops of
    the trace by a stack along its own walk, and returns its input where they do not pair.
12. **The interpreter.** `+eval-top` with `L` levels of calls is an oracle that is right below `L / 2` fuel. Two
    levels go for one unit of fuel because of point 3. A `%nok` on an atom formula crashes on both sides, a
    formula under `%bare` goes to `+mink`, and any other formula is answered by a `%full` poke, whose code
    satisfies the contract. Two traces agree when their frames do. A frame of a dynamic hint or of a failed
    scry is the same noun on both sides. Where `+mink` pushed `[%mean trap]`, the code pushed a constant that
    is what `+mack` gives on the trap (`%meac`), or the bell of the trap's arm with its arguments (`%meaf`),
    or a trap that `+soft-cons` rebuilt, and each prints the same tank.

## 3. Where to look

| for | open |
|---|---|
| the contract, and point 1 to 3 | `Interpreter/Contract.lean`, `Interpreter/NokBare.lean` |
| point 12 | `Interpreter/Theorems.lean` (the induction on the levels), `Interpreter/Statements.lean` |
| point 4 | `proofs/Model/Ska/NommSem.lean` (`Annot`), `Analysis/NommAgree.lean` |
| point 5 | `Analysis/FolLoop*.lean`, `Conv*.lean`, `Know*.lean`, `Strict*.lean`, `PokeConv.lean`, `PokeBake.lean` (the invariant of `long-ska`) |
| point 6 | `Compile/FinQRetInv.lean` (its head has the example), `FinAnnotS.lean` |
| that the analysis ends (read by `proofs/Total`) | the head of `Analysis/AnaEnds.lean` |
| the law of `+run` | `Run/`, with its own page |
| point 7 | `Compile/FinEnv*.lean`, `FinShape*.lean`, `FinMeanKonst.lean` |
| point 8 | `Compile/Fin.lean` and `FinOpen.lean` (the laws), `FinCo*.lean`, `FinBake.lean`, `FinSoft*.lean`, `FinStraight.lean` |
| point 9 | `Compile/FinDet*.lean`, `FinNeedDetMJ.lean` |
| the forward half of the contract for a cache entry | `Compile/Fwd*.lean` |
| point 10 | `Backward/BwdLift.lean`, `BwdLiftTop.lean`, `BwdLib.lean`. The statements for a cache entry are in `BwdToneCode.lean` |
| point 11 | `Optimizer/Opt.lean` (what each pass assumes and keeps), `GuardDriver.lean`, `Entry*.lean`, one group of `Opt*.lean` for each pass |
| the invariant of the state (point 2) | `Compile/FinSoundJoint.lean`, `Backward/BwdInvJ.lean` |
