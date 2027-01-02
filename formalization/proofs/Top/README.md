# The proof, as a sketch

The theorem is `ska_full : Ska.Full` in `Full.lean`. It rests on Lean's three standard axioms and on nothing else.
`Full` is the statement of `core/Statement.lean`:

    Loads ∧ CueCorrect ∧ NockEquivalence ∧ MockEquivalence ∧ Halts

This page says why each part is true. The directories named in section 7 have the details.

## 1. `Loads` and `CueCorrect`: the pill

Lean's kernel cues the pill and runs the lifecycle formula `[2 [0 3] 0 2]` on the log. The result is one
noun, and every `core` with `FromPill core` is that noun because Nock is deterministic. The pill is too big
to cue in one step, so the scripts cut the work into pieces and Lean checks each piece.

`CueCorrect` is the same kind of fact as section 2 proves for the compiler's arms: the Nock of `+cue` in
the pill's hoon.hoon computes the function `cue` of `core/Cue.lean`.

## 2. From Nock to Hoon

The other three parts speak about the Nock of `+poke`, `+eval-top`, `+eval-mook` and `+mock` inside the
pill. That Nock is too big to reason about directly, so every arm of `nock-compilation.hoon` is written
once more as a Lean function, by hand, after the Hoon. For each arm Lean then proves that the arm's Nock in
the pill computes this function. For example the gate of `+meet-sure` in the pill, slammed with `[a b]`,
returns the noun of what the Lean `meetSure a b` returns.

These proofs are written by scripts, and the compiler helps. SKA in the pill analyses its own `+poke`, and
the result is saved: for every bell of the compiler its formula and its nomm. Lean first checks, bell by
bell, that the nomm computes what the formula computes. After that every call in an arm's Nock is a known
direct call. Lean then runs the nomm of the arm step by step beside the Lean function. A call of another
arm is replaced by what was proved of that arm, and a recursive call by an induction hypothesis. The saved
analysis is not trusted, because Lean checks every bell of it.

From here on "the Hoon does X" is a statement about Lean functions, and it carries over to the Nock of the
pill. The rest of the proof is about the Hoon.

## 3. `Reach`: the invariant of the state

`Reach` starts at the core of the pill and takes `%full` and `%fast` pokes and runs of `+eval-top` and
`+eval-mook`. The interpreter changes the core only by the pokes that it sends: `%full` at the start of
`+eval-top`, and `%dire` for the bell of a call op. So it is enough to have an invariant of `state` that
holds of the empty state and that each of the three pokes keeps. Its clauses are what the next sections
need. For example: every entry of `code.long-ska` has a nomm that is right for its bell, a straight in
`nary.cache` or `mono.cache` calls only bells that have code, and the need of a compiled bell never changes
afterwards. An entry of `rets.cache` is a shape that every product of its bell has, a `%full` or `%dire`
poke leaves it as it is, and a bell with a straight in `nary.cache` has an entry in `rets.cache`.

## 4. `Halts`: a `%full` poke returns

The proof follows the `%full` branch of `+poke` arm by arm: `+ska-poke`, `+scc-of`, `+compiled-mono`
(which is `+compile-unary`, then `+compile-scc-in` for the callees, with `+rets-scc`, `+run`, `+kerf` and
`+to-straight` inside), then `+optimize`. For each arm it shows two things from the invariant: no `?>`,
`!!` or `got:by` on the way crashes, and every loop ends. Each loop has its own measure. For example
`resolve` in `fol-loop` ends because each `%he` turn replaces the subject sock by `+msg-sock` of it, which
is smaller. The pass loop of `+analyze` has a measure on its stack and graph. The stack is finite because `+recursive-call`
checks a call against all functions of its formula in progress once there are 1,024 of them (`stackGuard`, `AnalysisEnds.lean`). The loop of `+rets-scc`
counts its turns down, and it goes into the SCC of a callee only downward in the order of the SCCs. The
sweep loop of `+compile-scc-in` ends because the shapes in `map-local` only lose parts and the entries of
`sure.cache` only shrink while no shape moves.

## 5. The contract of compiled code

The contract of a bell `[bus fol]` says: on every subject that fits `bus`, the straight of the bell, run
as `+eval-blob` runs it, returns a tone exactly when `+mink` returns one on `[sub fol]`, and the two tones
agree. A product and a block are equal. Two crash traces agree frame by frame, and a `%mean` frame may
differ as a noun when both sides give the same tank.

Every straight that a `%full` or a `%dire` poke answers with satisfies the contract. The proof goes through
the compiler in the order of the Hoon.

1. Analysis (`+ska-callgraph`, `fol-loop`, `+analyze`). The nomm of a bell, read as a program in which a
   direct call runs the callee's nomm, returns what `+mink` returns on the bell's formula, on every subject
   that fits the bell's sock. A direct call is right because the analysis knew the callee's formula and a
   sock of its subject. The guesses made inside a cycle are right once `+analyze` has converged.
2. Baking (`+bake-graph`, `+know`). Folding a nomm with what all callers know keeps that.
3. Code emission (`+run`). The blocks emitted for a nomm, started with the parts of the subject that the
   need names, compute what the nomm computes. This is an induction over the nomm, and it is the largest
   part of the proof.
4. Closing an SCC (`+compile-scc-in`, `+rets-scc`, `+kerf`, `+soft-done`, `+to-straight`). `+rets-scc`
   finds for each member a shape that every product of the member has, so the member may return its product
   in the parts of that shape and a caller may receive it in them. The straight in the cache computes what
   the emitted blocks compute.
5. `+optimize`. Each of the five passes keeps what a straight computes. The passes need single assignment
   and reads behind writes, which is a fact about the output of `+run`.

The contract has two directions. Forward ("`+mink` returns, so the code returns the same") is an induction
on the run of `+mink`. Backward ("the code returned, so `+mink` returns the same") has no such run to
follow. It is derived from the forward direction: if `+mink` did not return, one could let it answer the
missing call once with a crash and once with a block, and the same run of the code would have to agree
with both.

## 6. `NockEquivalence` and `MockEquivalence`: the interpreter

`+eval-top` asks for code by a `%full` poke and runs it by `+eval-blob`. A call op sends a `%dire` for its
bell, and an indirect call runs `+eval-top` again. Where the callee returns its product in parts,
`+eval-blob` takes the product apart by the callee's entry of `rets.cache`, which is the entry that the
caller was compiled against (section 3). Every answer satisfies the contract (section 5) and the
pokes return (section 4), so by induction the run of `+eval-top` returns a tone exactly when `+mink` does,
and the tones agree. A formula under `%bare` goes to `+mink` itself.

`NockEquivalence` is the case of a product. Nock without a scry is `+mink` that does not block, which is why
the direction from `+eval-top` to Nock asks for the scry gate `~`. `MockEquivalence` adds the other tones:
`+eval-mook` prints the trace that `+eval-top` left to the same toon as `+mook` prints the trace of `+mink`,
because frames that agree give the same tanks.

The pill's interpreter also asserts what the runtime takes for granted of the code, and the model with the
assertions (`interpH`, `proofs/Sound/Interpreter/Checked.lean`) is what the pill's Nock computes. An assertion
only takes runs away, so the direction from the interpreter to Nock and to `+mock` is proved as before. The
other direction needs that no assertion fires on the code of the compiler. That is `Top.pillChecksPass`, a
theorem with one part for each kind of assertion. That the hints pair up on the path that runs
(`PairPass`, `proofs/Sound/Interpreter/ChecksParts.lean`) is derived from a statement about code
(`pairPass_of_code`, `proofs/Sound/Interpreter/PairOf.lean`): block `0` of the code that a poke answers with is
`Safe` at the empty stack of open hints, the static bracket. Every pass of `+optimize` keeps the bracket
(`Opt.optArm_safe`, `proofs/Sound/Optimizer/SafeDriver.lean`; the passes are in `SafeStruct.lean` and
`SafeWalks.lean` beside it, `+switch-chains` in `SwitchSane.lean`). The straight that a compile hands to
`+optimize` has the bracket (`safeIn`, `proofs/Link/State/PairCore.lean`): no op of the walk of `+run` opens a
hint without the op that closes it on every way on, `+kerf`, `+collapse-shape`, `+coerce-lazy`, the load of the
baked registers and `+coerce-soft` write no hint op, `+soft-emit` rewrites the three blocks of an open call so
that each is safe where its first text was, and `+to-straight` drops only blocks without ops
(`proofs/Sound/Run/Hin*.lean`, put under the statics of a compile in `proofs/Total/PairIn.lean`).
Five more statements about the assertions are theorems. One is
`cluePass_pill` (`proofs/Link/State/ClueCore.lean`): on the path that runs, the clue register of `%hdp`, `%hde`
and `%htp` holds a value. It follows from a statement with no run in it (`ClueCode`, `cluePass_of_code`,
`proofs/Sound/Interpreter/ClueOf.lean`): the clue register is a real read of its op, and every real read on every
path from the entry of the cached code finds a value (`Opt.ReadsOK`, which the code of `+run` has by the
certificate of the registers that may hold poison and which every pass of `+optimize` keeps). Two are `arityPass_pill` and `framePass_pill`
(`proofs/Link/State/ArityCore.lean`): on the path that runs, a call passes as many arguments as the code of its
callee takes, and a `%meaf` frame that `+eval-mook` renders holds as many arguments as the code of its bell takes.
The second follows from the first's premise because every `%meaf` frame of a trace was pushed by a `%hmp` op, which
is written like a call (`TraceCnt`, `framePass_of_code`, `proofs/Sound/Interpreter/FrameOf.lean`). The first follows from a statement with
no run in it (`ArityCode`, `arityPass_of_code`, `proofs/Sound/Interpreter/ArityOf.lean`): every call by arguments
of the cached code passes as many registers as the need counts that a `%dire` of its callee answers with
(`InvAr`, `proofs/Sound/Compile/FinArity.lean`; the walk writes a call with the registers of the need its
environment has for the callee, `proofs/Sound/Run/ArFinish.lean`), the needs a `%dire` answers with only grow over
the pokes of a run, and the code of a bell takes as many arguments as its need counts. Another is `retPass_pill` (`proofs/Link/State/RetCore.lean`): `%don` and a call by the whole
subject return one noun, `%dox` returns the parts its caller takes, through every chain of tail calls, and
`rets.cache` keeps the shape of a callee over its run. It follows from a statement with no run in it
(`RetCode`, `retPass_of_code`, `proofs/Sound/Interpreter/RetOf.lean`): the cached code of a bell is well formed
as to products in parts at the shape that the table of shapes of the state has for the bell, and at every table
with the entries of that one (`CacheFit`, `pokeFit`, `proofs/Total/RetsFit.lean`), so the callee of a tail call
has an entry equal to the shape of the caller; the table and `rets.cache` only grow over the pokes of a run
(`shapeSt_poke`, `retsSt_poke`). The fourth is
about the compiler alone: the code that a poke answers with passes `+eval-sane` (`saneCode_of`,
`proofs/Link/State/SaneCore.lean`): every block of the map ends in exits to blocks, with as many arguments as the
target has parameters and none from a test, the constant of a `%lti` is a direct atom, a product comes in eight
parts at most, and of the blocks that block 0 reaches no jump leads back and no register is written twice or is
an argument. A function whose blocks have `Opt.SaneInv` (`proofs/Sound/Optimizer/SaneInv.lean`) passes the check
(`evalSane_of_inv`, `proofs/Link/Interpreter/SaneOf.lean`). The straight that a compile hands to `+optimize`
defines no argument register (`argsFreeIn`, `proofs/Total/ArgsIn.lean`), so the loop of `+optimize` hands
`+switch-chains` blocks with `Opt.PreSw` (`optArm_parts`, `proofs/Sound/Optimizer/PreSw.lean`), and
`+switch-chains` takes blocks with `PreSw` to blocks with `SaneInv`, at shapes of eight registers at most
(`switchChains_sane`, `proofs/Sound/Optimizer/SwitchSane.lean`): the nodes of its trees jump down the tree or
out of the chain, pass nothing, hold the `%imm` of one case each, and compare with the constant of a case, which
is a direct atom. The two bounds on products in parts follow because every straight of the caches is well
formed at shapes of eight registers at most (`RetsAnnB`, `stepRetsB`, `proofs/Total/RetsBound.lean`): an entry of
the table of shapes that a compile reads is a trim at `rets-max`, which is 6 (`retsX_bound`).

## 7. Where to look

| for | open |
|---|---|
| the statement | `core/Statement.lean` |
| the last step: the five parts from the facts below | `proofs/Top/Assembly.lean`, `Full.lean` |
| section 2: the Nock of the pill computes the Lean functions | `proofs/Link`, `proofs/generated` |
| the Lean functions of the arms | `proofs/Model`, and beside the proofs that use them |
| sections 5 and 6 | `proofs/Sound` (its subdirectories follow the five steps, then `Interpreter`) |
| section 4, and the invariant of section 3 | `proofs/Total` |
| Nock, `cue` and the pill in the forms the proofs compute with | `proofs/Nock` |
