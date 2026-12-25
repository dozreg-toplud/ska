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
