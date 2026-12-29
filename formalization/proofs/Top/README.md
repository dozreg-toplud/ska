# The proof, as a sketch

The theorem is `ska_full : Ska.Full` in `Full.lean`. It has no hypothesis and rests on Lean's three standard
axioms. `Full` is the statement of `core/Statement.lean`:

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
the pill computes this function. For example, the link for `+trim-worker` identifies
the selected arguments and the renamed blocks returned by the gate.

Some links are generated and others are proved directly against the gate formulas. SKA in the pill analyses its own `+poke`, and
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
`nary.cache` or `mono.cache` calls only bells that have code, and extending the code table preserves existing
worker layouts. A change of the ring table clears the affected caches. The gate proofs use the
pending registrations of the current core, including any registrations just added by a scan.

## 4. `Halts`: a `%full` poke returns

After `+ska-poke`, the root bell is in the code table. The compiler can answer a request for any
known bell in either mode. A unary cache miss compiles the body, optimizes it, runs `+workers` on
its split destinations and trims the calls. A split request runs `+workers` on the requested bell.
Both paths finish with switch conversion.

Discovery visits each new bell once. Its successors are in the finite code table. The second worklist
starts new masks empty and adds live arguments. Only a change to a mask can enqueue more callers,
and each mask has a finite set of possible argument indices. The fixed point agrees with the least
solution over the whole table. The closure proof includes both deferred frame operations.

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
4. Body generation and optimization. The entry proof relates the allocated registers, baked inputs
   and any reconstructed subtrees to the subject. The optimizer preserves execution of that body.
5. Trimming and switch conversion. A call projects the callee's argument list by its live mask.
   Deferred frames use the same projection. The backward walk, register renaming and final switch
   pass preserve execution under that correspondence.

A split can lose all its operands while still requiring a cell. The proof keeps the pair check in a
logical layout. `Workers.lean` proves that using this layout for the need field of an internal
`%dire` response preserves interpreter execution at every fuel level. The gate proof uses the exact
response of the pill. `Assembly.Via` transfers the result using equality of executions and the
unchanged `%full` and `%fast` responses.

The contract has two directions. Forward ("`+mink` returns, so the code returns the same") is an induction
on the run of `+mink`. Backward ("the code returned, so `+mink` returns the same") has no such run to
follow. It is derived from the forward direction: if `+mink` did not return, one could let it answer the
missing call once with a crash and once with a block, and the same run of the code would have to agree
with both.

## 6. `NockEquivalence` and `MockEquivalence`: the interpreter

`+eval-top` asks for code by a `%full` poke and runs it by `+eval-blob`. A call op sends a `%dire` for its
bell, and an indirect call runs `+eval-top` again. Every answer satisfies the contract (section 5) and the
pokes return (section 4), so by induction the run of `+eval-top` returns a tone exactly when `+mink` does,
and the tones agree. A formula under `%bare` goes to `+mink` itself.

`NockEquivalence` is the case of a product. Nock without a scry is `+mink` that does not block, which is why
the direction from `+eval-top` to Nock asks for the scry gate `~`. `MockEquivalence` adds the other tones:
`+eval-mook` prints the trace that `+eval-top` left to the same toon as `+mook` prints the trace of `+mink`,
because frames that agree give the same tanks.

## 7. Where to look

| for | open |
|---|---|
| the statement | `core/Statement.lean` |
| the final theorem | `proofs/Top/Full.lean`, `Candidate.lean`, `Assembly.lean` |
| the worker compiler and the state invariant | `proofs/Top/WorkerCompiler.lean`, `WorkerState.lean`, `Workers.lean` |
| compilation of a known bell | `proofs/Link/Workers/Answer.lean`, `Program.lean`, `Stable.lean` |
| execution after pruning | `proofs/Sound/Workers/PullEntry.lean`, `ForwardMap.lean`, `Escape.lean` |
| section 2: the Nock of the pill computes the Lean functions | `proofs/Link`, `proofs/generated` |
| the Lean functions of the arms | `proofs/Model`, and beside the proofs that use them |
| sections 5 and 6 | `proofs/Sound` (its subdirectories follow the five steps, then `Interpreter`) |
| section 4, and the invariant of section 3 | `proofs/Total` |
| Nock, `cue` and the pill in the forms the proofs compute with | `proofs/Nock` |
