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

lake builds as many files at a time as it has threads to run on.  Held to one
thread of each core of a 16-core machine (16 of its 32 threads), so that it
builds 16 files at a time, `lake build proofs.Top.Full` takes about 10 minutes
from an empty build directory (10 min 1 s for its 3,295 jobs).  In a build of
the tree one change earlier, the Lean processes together held 8.0 GB and
10.5 GB of memory at two samples taken in its second half; their peak was not
measured.  With the file cache of the operating system counted, that build
reached 17.2 GB.  On all 32 threads the
build was not measured at this state of the tree.  On a machine with less
memory, set `LEAN_NUM_THREADS`, the number of files built at a time: with
`LEAN_NUM_THREADS=8` the build stays under 17 minutes and 6 GB.  The largest
file needs 2.4 GB.  (The numbers of these last two sentences were measured at
an earlier state of the tree and not again.)
