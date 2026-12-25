# `Nock`: Nock in the forms that proofs can work with

This page continues sections 1 and 2 of [`Top/README.md`](../Top/README.md). There Lean cues the pill, runs
the lifecycle formula and runs the Nock of an arm. `core/Nock.lean` states Nock as a relation, by the rules
of the specification, and a relation cannot be run. This directory has the function that can be run and the
tools around it. It has no theorem about the compiler.

## 1. What is proved

1. The function `nock s f` returns `p` exactly when `core/Nock.lean` derives `p` for the subject `s` and the
   formula `f`. This is `nock_eq_some_iff_spec` in `SpecEquiv.lean`. Every theorem of `proofs/Link` speaks of
   `nock`, and this theorem makes it speak of the Nock of `core/`.
2. A decoding of the pill in pieces gives the value of `cue` of `core/Cue.lean` on the pill. This is
   `cue_of_dec` in `CueRel.lean`.

## 2. Why it is true

1. **The function.** Nock may run for ever, and Lean accepts a recursive function only when it sees that it
   ends. So `nock` returns an `Option` and is defined by `partial_fixpoint`, which reads a run that does not
   end as `none`. A crash is `none` too. The text of `nock` is the Nock specification line by line. That it
   agrees with the relation is proved through a second form of the relation (`Spec.lean`), in which an axis
   is a number and `6` has one rule for each branch. A subject and a formula have at most one product,
   because `nock` is a function.
2. **A subject with variables.** A link speaks of every sample, so its subject is a core whose sample is a
   variable. There is one rewrite rule for each opcode, and Lean's simplifier runs Nock with them. For
   example `[8 [1 0] 0 6]` on any subject `s` is rewritten to axis 2 of `s`, and `s` stays a variable.
3. **Two things keep such a run small.** A fetch by a literal axis opens the subject only along the path of
   the axis, so a fetch into hoon.hoon of the pill does not unfold megabytes. A formula that is a named
   constant stays closed until the proof opens it, so a loop does not unfold for ever.
4. **Induction over a loop.** A loop in Nock is a formula that runs itself by `2` or `9`, and `nock` gives no
   number to do induction on. So there is Nock with calls at most `k` deep. What it returns `nock` returns,
   and what `nock` returns it returns for some `k`. A proof about a loop that is written by hand is an
   induction on `k`.
5. **The pill in pieces.** Lean's kernel cannot cue the whole pill in one step. A relation says "the bits of
   the atom from position `b` to `e` encode the noun `n`", and for a cell it is made of the same fact for the
   head and for the tail. So each piece is checked alone and names the pieces under it. The table of
   back-references of `cue` is a fixed list of nouns. A decoding that starts at bit 0 and ends at the highest
   bit of the atom gives `cue`.

## 3. Where to look

| for | open |
|---|---|
| `nock`, the rule of each opcode | `Run.lean`. The set of rules and the fetch by a literal axis are in `Exec.lean` |
| the relation in its second form, `nock` against `core/Nock.lean` | `Spec.lean`, `SpecEquiv.lean` |
| Nock with a fuel, and the tactic that lets the kernel evaluate both sides of an equation | `Fuel.lean`, `Sound.lean`, `KernelRfl.lean` |
| point 4 | `Iter.lean` |
| `core/Statement.lean` said with `nock` (a pull, a slam, a poke, `+eval-top`) | `StatementEval.lean` |
| which pokes are issued at all (`%full`, `%fast`, and `%dire` by the interpreter) | `Hot.lean` |
| point 5 | `CueRel.lean`, `CueTac.lean` (the tactic for one piece), `CuePill.lean`. The pieces are in `proofs/generated/Pill/Cue/` |
