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

`proofs/README.md` names the directories of the proof in the order of the
argument and says what each one proves.  Every directory has a proof sketch of
its own.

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

lake builds as many files at a time as the machine has threads.  On 16 cores
with 32 threads the build takes about 9 minutes, and the Lean processes
together need up to 14 GB of memory; the largest file needs 2.4 GB.  (Measured
from an empty build directory for the whole tree, `lake build`, which builds a
few files more than `proofs.Top.Full`.)  On a machine with less memory, set
`LEAN_NUM_THREADS`, the number of files built at a time: with
`LEAN_NUM_THREADS=16` the build takes about 10 minutes and 9 GB, with
`LEAN_NUM_THREADS=8` it stays under 17 minutes and 6 GB.  (These two were
measured at an earlier state of the tree and not again.)
