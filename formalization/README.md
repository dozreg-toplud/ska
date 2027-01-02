# SKA formalization

A Lean 4 proof that the SKA compiler and its interpreter, taken as the Nock
inside the steel pill `pill/steel.pill`, agree with Nock.  The compiler is not
ported to Lean, or rather its port is not trusted: the proof is about the pill's
Nock. The toolchain is named in `lean-toolchain`, and there are no dependencies.

## The statement

`core/Statement.lean`, `Formalization.Ska.Full`:

```lean
def Full : Prop :=
  Loads ∧ CueCorrect ∧ NockEquivalence ∧ MockEquivalence ∧ Halts
```

`core/` is the trusted part and holds no proofs: the Nock specification
(`Nock.lean`), `cue` (`Cue.lean`), the pill as an atom (`Pill.lean`) and the
statements (`Statement.lean`).  It imports nothing from `proofs/`.

## The proof

`proofs/Top/Full.lean`:

```lean
theorem ska_full : Ska.Full
```

The theorem has no hypothesis.  The analysis ends (`analysisEnds`,
`proofs/Top/AnalysisEnds.lean`): once 1,024 functions of one formula are in
progress, `+recursive-call` checks a call against all of them (`stackGuard`,
`proofs/Sound/Analysis/PassStack.lean`).  The Nock of
`+eval:ev` computes the model `evalM` (`evalM_link`,
`proofs/Link/Analysis/EvEvalLink.lean`), and the answers of `evalM` are right
(`evalM_sound`, `proofs/Total/EvSound.lean`).

The interpreter asserts
what the runtime takes for granted of the code it is given: `+eval-sane` of a
whole function, the pairing of the hints, the clue registers of the dynamic
hints, the shape a product comes in, and the count of the arguments of a call
and of a `%meaf` frame of a trace.  That no assertion fires on the code of
the compiler is proved (`Top.pillChecksPass`), one theorem for each kind of
assertion.  The hints pair up on the path that runs (`pairPass`,
`proofs/Link/State/PairCore.lean`).  This follows from a statement about one
compile and not about runs, pokes or the optimizer (`safeIn`):
block `0` of the straight that a compile hands to `+optimize` is `Safe` at
the empty stack of open hints (`proofs/Sound/Interpreter/PairOf.lean`),
where `Safe` of a block and a stack says that the ops of the block step the
stack (a prologue pushes, an epilogue pops the entry of its kind and tag),
that the stack is empty where the activation ends, and that every block it
may jump to is `Safe` at the stack behind the ops.  The walk of `+run`, the
finish of the soft calls and `+to-straight` keep it
(`proofs/Sound/Run/Hin*.lean`, `proofs/Total/PairIn.lean`), every pass of
`+optimize` keeps it (`Opt.optArm_safe`,
`proofs/Sound/Optimizer/SafeDriver.lean`), and the hints pair up
on the path that runs through code that has it (`pairPass_of_code`).
The clue register of `%hdp`, `%hde` and
`%htp` holds a value where it is read (`cluePass_pill`,
`proofs/Link/State/ClueCore.lean`): the clue register is one of the real
reads of its op, and every real read on every path from the entry of the
code finds a value (`Opt.ReadsOK`, `proofs/Sound/Interpreter/ClueOf.lean`).
The code of a
poke passes `+eval-sane` (`saneCode_of`, `proofs/Link/State/SaneCore.lean`):
the passes of the optimizer and `+switch-chains` keep the static invariant
of the check (`proofs/Sound/Optimizer/SwitchSane.lean`), and no shape of
`rets.cache` has more than six registers (`proofs/Total/RetsBound.lean`).
A product returns in the shape its caller takes (`retPass_pill`,
`proofs/Link/State/RetCore.lean`): the cached code of a bell returns in the
shape that the table of shapes has for the bell, and an entry of that table
and of `rets.cache` never changes over the pokes of a run
(`proofs/Total/RetsFit.lean`, `proofs/Sound/Interpreter/RetOf.lean`).
A call passes as many arguments as the code of its callee takes
(`arityPass_pill`, `proofs/Link/State/ArityCore.lean`): a call by arguments
is written with the registers of the need of the callee that the compile
read (`proofs/Sound/Run/ArFinish.lean`), a later `%dire` answers with code of
the same need (`proofs/Sound/Compile/FinArity.lean`), and the count of the
arguments of that code is the count of its need
(`proofs/Sound/Interpreter/ArityOf.lean`).  A `%meaf` frame that `+eval-mook`
renders holds as many arguments as the code of its bell takes
(`framePass_pill`, the same file): a `%hmp` op is written like a call, and
every `%meaf` frame of a trace was pushed by one
(`proofs/Sound/Interpreter/FrameOf.lean`).
The proof uses `Top.pillChecksPass` only for the direction from Nock and from
`+mock` to the pill's interpreter.  `Loads`, `CueCorrect`, `Halts` and the
direction from the interpreter to Nock and to `+mock` do not use it, but no
theorem states them apart.

`proofs/Top/README.md` is a sketch of the whole proof.  `proofs/README.md` says
which directory holds which part.

## How to verify

```sh
cd formalization
python3 proofs/generated/tools/pill2core.py --check pill/steel.pill core/Pill.lean
lake build proofs.Top.Full
```

The first command checks that `core/Pill.lean` is the pill file, byte for
byte.  The second must end with exit code 0, and its output must hold the line

```
'Formalization.ska_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

On a 16-core machine, held to 16 threads, `lake build proofs.Top.Full` takes
about 8 minutes from an empty build directory and about 13 GB of memory.  With
less memory, set `LEAN_NUM_THREADS`, the number of files built at a time.  The
largest file needs 7 GB.

To have the theorem judged against the statement, on Linux with `bubblewrap`
installed:

```sh
lake comparator
```

It reads `comparator.json`.  `Challenge.lean` states `Formalization.ska_full`
with no proof and imports `core/` alone.  The command builds it and
`proofs.Top.Full` in a sandbox and accepts the proof if the two statements are
the same, with the same definitions under them, if the proof depends on no
axiom but the three above, and if the kernel accepts an export of it.  It must
end with `Your solution is okay!`.  After the build above it takes about 17
minutes and 6 GB of memory, and writes an export of 3.8 GB to the temporary
directory.

## A known limitation

The runtime refuses a function in which a register, the count of arguments or
the count of blocks is not a direct atom below 2^32-1, and a call with 2^32
arguments or more.  The refusal is clean: the runtime runs the formula with its
plain interpreter instead.  The theorem does not show the refusal unreachable,
and the interpreter does not assert the bound: the compiler has no bound on
the size of its code, so the assertion would fire on code of the compiler and
`Full` would be false.
