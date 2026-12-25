# Nock: the tools that every other directory uses to talk about Nock

Directory: `proofs/Nock/` (14 Lean files, about 3,000 lines). All paths below are relative to
`formalization/`.

This directory has no theorem about the compiler. It turns the definitions of `core/`, which are
written to be read, into forms that proofs can work with, and it proves that each form says the same as
the definition in `core/`.

## Summary

**What is proved.** `core/Nock.lean` states Nock as a relation: `Nock s f p` says that the formula `f`
on the subject `s` reduces to `p`, by the rules of the specification. A relation cannot be run. This
directory defines a function `nock s f` that can be run, and proves:

    theorem nock_eq_some_iff_spec {s f p : Noun} : nock s f = some p ↔ Nock s f p

(`SpecEquiv.lean`). In words: the function returns `p` exactly when the specification derives `p`.
Every link of `proofs/Link` is a statement about `nock`, and this theorem is what makes such a statement
a statement about the Nock of `core/`.

**What else is here.**

1. Rewrite rules and a `simp` set that run `nock` on a subject that is partly a variable
   (`Run.lean`, `Exec.lean`). This is how a link opens the Nock of an arm.
2. Nock by the depth of its calls (`Iter.lean`), for induction over a loop.
3. The definitions of `core/Statement.lean` restated with `nock` (`StatementEval.lean`).
4. The tools that prove `cue` of the pill piece by piece (`CueRel.lean`, `CueTac.lean`,
   `CuePill.lean`).

**Where to start reading.** `core/Nock.lean` first. Then `Spec.lean` and the definition of `nock` at the
top of `Run.lean`, and the statement above.

## 1. Three forms of Nock and why

| form | what it is | file | used for |
|---|---|---|---|
| `Nock s f p`, `Fas`, `Hax` | the specification, as inductive relations with one rule for each line of the Nock definition. `Fas` is `/` and `Hax` is `#`, with the axis a noun | `core/Nock.lean` | the final theorem is stated with it |
| `Eval s f p`, `Slot`, `Edit` | the same relations in a form that is easier to do induction on: the axis is a `Nat`, opcode 6 is two rules (one for the test result 0, one for 1), and a variable that only an atom can fill is an atom | `Spec.lean` | proofs by induction on a derivation |
| `nock s f`, `slot? axis s`, `edit? axis r s` | functions that return an `Option`. `none` is a crash or a run that does not end | `Run.lean`, `Fuel.lean` | everything that computes |

The theorems that tie them (`SpecEquiv.lean`, `Run.lean`, `Sound.lean`):

    theorem fas_iff_slot {n : Nat} {s p : Noun} : Fas (A n) s p ↔ Slot n s p
    theorem nock_iff_eval {s f p : Noun} : Nock s f p ↔ Eval s f p
    theorem nock_eq_some_iff {subject formula out : Noun} :
        nock subject formula = some out ↔ Eval subject formula out

and `slot?_iff`, `edit?_iff` for the tree addressing. Nothing in `Spec.lean`, `Fuel.lean` or `Run.lean`
is trusted: a mistake in `Eval` or in `nock` would make these theorems unprovable.

`Eval.deterministic` (`Run.lean`): a subject and a formula have at most one product. It follows at once
from `nock` being a function.

## 2. How `nock` is defined

Nock may not end, and Lean accepts a recursive function only when it can see that it ends. `nock` is
defined with Lean's `partial_fixpoint`, which accepts a function into `Option` whose recursion may go on
for ever, and reads a run that does not end as `none`. The definition is the Nock specification line by
line:

    def nock (subject formula : Noun) : Option Noun :=
      match formula with
      | Noun.cell (Noun.cell b c) d => do
          let left ← nock subject (C b c)
          let right ← nock subject d
          pure (C left right)
      | Noun.cell (Noun.atom 0) (Noun.atom axis) => slot? axis subject
      | Noun.cell (Noun.atom 1) noun => some noun
      | Noun.cell (Noun.atom 2) (Noun.cell b c) => do
          let subject' ← nock subject b
          let formula' ← nock subject c
          nock subject' formula'
      ..

`C` builds a cell and `A` an atom. The `do` block stops with `none` as soon as one step gives `none`.

`Fuel.lean` has a second executable form, `evalFuel fuel s f`, which counts its steps down from `fuel`.
`evalFuel_sound` (`Sound.lean`) says that a run that returns within its fuel is a derivation of `Eval`.
It lets Lean's kernel compute a concrete evaluation and hand back a fact about the relation.

## 3. Running Nock on a subject with variables (`Run.lean`, `Exec.lean`)

A link has to say what the Nock of an arm does for EVERY sample, so the subject in it is a core whose
sample is a variable. `Run.lean` proves one rewrite rule for each opcode (`nock_op0` to `nock_op11_atom`,
`nock_cell`), and `Exec.lean` collects them in the `simp` set `nock_exec`.

For example, for the formula `[8 [1 0] 0 6]` on a subject `s`, the rules rewrite `nock s [8 [1 0] 0 6]`
to `nock [0 s] [0 6]` and then to `slot? 6 [0 s]`, which is `slot? 2 s`. In Lean:

    example (s : Noun) :
        nock s (C (A 8) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) = slot? 2 s := by
      simp only [nock_exec]

This example is not in the tree. It was checked: Lean accepts it as written. The subject `s` stays a
variable, and the last step, from axis 6 of `[0 s]` to axis 2 of `s`, is done by the program of point 1
below. On the subject `[[5 7] 9]` the same `simp` gives `some [5 7]`.

Two points of `Exec.lean` matter in practice.

1. `slot? axis subject` with a literal axis is computed along the cells of the subject by a small
   program that also builds the proof (a simproc). A definition such as a core from the pill is opened
   only along the path that the axis names. Without this, every `slot?` into the standard library would
   unfold megabytes.
2. A formula that is a named constant stays closed. `nock subject dec.loop` is not rewritten until the
   proof opens `dec.loop` or supplies a theorem about it. That keeps a loop from unfolding for ever.

## 4. Induction over a loop (`Iter.lean`)

A loop in Nock is a formula that calls itself by opcode 2 or 9. `nock` gives no number to induct on.
`Iter.lean` supplies one.

`nockW call s f` runs `f` on `s` like `nock`, by recursion on the formula, except that the two opcodes
that run a computed formula hand it to the function `call`. `iterN k` is Nock with calls at most `k`
deep:

    def iterN : Nat → Noun → Noun → Option Noun
      | 0 => fun _ _ => none
      | k + 1 => nockW (iterN k)

    theorem iterN_sound : ∀ (k : Nat) (s f : Noun), Below? (iterN k s f) (nock s f)
    theorem iterN_complete {s f p : Noun} (h : nock s f = some p) : ∃ k, iterN k s f = some p

Read aloud: what `iterN k` returns, `nock` returns, and what `nock` returns, some `iterN k` returns. So
a proof that the Nock of a loop computes a model function inducts on `k`. The loop's calls to itself
are met at `iterN k`, and the calls to other gates are met by their theorems about `nock`.

## 5. The statement of the final theorem in the form the proofs use (`StatementEval.lean`, `Hot.lean`)

`core/Statement.lean` defines what it is to pull an arm, to slam a gate, to poke the compiler's core, to
run `+eval-top`, all with `Nock`, `Fas`, `Hax`. `StatementEval.lean` restates each with `nock` or `Eval`
(`pull_iff_nock`, `slam_iff_nock`, `poke_def`, `top_def`, `mook_def`, `mock_def`,
`nockEquivalence_iff_eval`). The assembly works with these forms.

`Hot.lean` defines `Issued`: the three kinds of pokes that are issued at all. The statement admits
`%full` and `%fast` from outside, and the interpreter itself issues `%full` and `[%dire bell flag]`.
Nothing is asked of a `%jets` poke or of a noun that is no ovum.

## 6. `cue` of the pill (`CueRel.lean`, `CueTac.lean`, `CuePill.lean`)

The first clause of the final theorem says that the pill holds the core (`FromPill` of
`core/Statement.lean`): `cue` of `core/Cue.lean` applied to the pill atom gives an event log, and Nock on
that log by the lifecycle formula gives the core. Lean's kernel cannot run `cue` on the whole pill in
one step.

(The second clause, that the Lean `cue` and the `+cue` of the core in the pill agree, is not proved
here. Its files are `Cue.lean`, `CueLink.lean`, `CueRub.lean` of `proofs/Link/Hoon`.)

`CueRel.lean` defines a relation `Dec a KV b n e i i'`: the bits of the atom `a` from position `b` to
`e` encode the noun `n`. A derivation of `Dec` for a cell is made of derivations for its head and its
tail, so the pill can be checked in pieces that refer to each other by name. The table of
back-references of `cue` is replaced by a fixed list `KV` of the nouns that are referred to back. The
theorem that makes the pieces count:

    theorem cue_of_dec {a : Nat} {KV : Nat → Nat × Noun} {n : Noun} {E i : Nat}
        (d : Dec a KV 0 n E 0 i) (hE : bits a (E - 1) 1 = 1) : cue a = some n

Read aloud: a derivation that starts at bit 0 and ends on the last one bit of the atom gives `cue`.

`CueTac.lean` is the tactic `cue_dec`, which proves one piece: it walks the noun and the bits together
and leaves every comparison to the kernel. The generated files of `proofs/generated/Pill/Cue/` are one
`by cue_dec` for each piece. `CuePill.lean` states the pill as the glue of its chunks, so that a piece
reads only a window of the bits.

## 7. Two small files

`KernelRfl.lean`: the tactic `kernel_rfl` closes `a = b` by letting the kernel evaluate both sides,
which is much faster than the evaluator of the elaborator. The generated tables use it. `Attr.lean`
declares the `simp` set `nock_exec`.

## 8. What was checked and what was not

1. A second pass compared the quoted statements and the quoted definitions of `nock` and `iterN` with
   the sources. They agree. No proof of this directory was read through, except that
   `Eval.deterministic` is three lines from `nock_of_eval`, as section 1 says.
2. The example of section 3 was run through `simp only [nock_exec]` in a scratch file against the built
   tree, and Lean accepts it.
3. Section 6: that the first clause of the final theorem is proved from `cue_of_dec` through the
   generated files is what the head of `CueRel.lean` and the use of `cue_of_dec` in the generated
   directory say. It was not followed to the final theorem.
4. Section 6, the remark on the second clause: the three file names exist. They were not opened.
