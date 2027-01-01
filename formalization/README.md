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
about 10 minutes from an empty build directory and about 12 GB of memory.  With
less memory, set `LEAN_NUM_THREADS`, the number of files built at a time.  The
largest file needs 2.4 GB.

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
