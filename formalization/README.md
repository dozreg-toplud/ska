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
statements (`Statement.lean`).  It imports nothing from `lemmas/`.

## The proof

`lemmas/Link/Heavy/Full.lean`:

```lean
theorem ska_full : Ska.Full
```

## How to verify

```sh
cd formalization
python3 tools/pill2core.py --check pill/steel.pill core/Pill.lean
LEAN_NUM_THREADS=1 lake build lemmas.Link.Heavy.Full
```

The first command checks that `core/Pill.lean` is the pill file, byte for
byte.  The second must end with exit code 0, and its output must hold the line

```
'Formalization.Link.ska_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The largest file needs 17 GB of memory, which is why the build runs one file
at a time.
