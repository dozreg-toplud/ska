# `Link`: the Nock of the pill computes the Lean functions

This page continues section 2 of [`Top/README.md`](../Top/README.md). That sketch says that every arm is
written once more as a Lean function, that SKA's analysis of its own `+poke` is saved and checked bell by
bell, and that the nomm of an arm is then run beside the Lean function. Here is how each of these steps
works. The saved analysis is the file `pill/skadump.jam`.

## 1. What is proved

1. For every arm that a poke reaches there is a theorem of one form, which this page calls the link of the
   arm: the Nock of the arm in the pill, run on the nouns of typed arguments, returns the noun of what the
   arm's Lean function returns on those arguments. For example `+mink` on the gate of `+meet-sure` with the
   sample `[a b]` returns `[%0 x]`, where `x` is the noun of `meetSure a b`. This holds for all `a` and `b`
   of the Lean type of `need-ordered`, for every scry gate, and for every context of the gate that fits
   what the sock of the bell knows of it.
2. The links are joined from the leaves upward. The final theorem takes the link of `+poke` (`State/`), the
   links of `+eval-top`, `+eval-mook` and `+mock` (`top_iff`, `mook_iff`, `run_iff`, `mock_iff` in
   `Interpreter/Connect.lean`), and the link of `+cue` (`cueLink` in `Hoon/CueLink.lean`).

## 2. Why it is true

1. **Typed arguments.** Each mold that stands in a gate header has a Lean type and a function from that type
   to nouns, both written by hand (`Molds/`). A Lean function that can crash returns an `Option`, and its
   link is stated where the function returns. Such a link says nothing where the Hoon crashes. The final
   theorem needs that the Nock crashes too in two places, and they are proved apart: a `%full` poke with an
   atom formula, and a `%fast` poke on which the Lean function does not return.
2. **Lean checks the analysis of one bell.** The invariant of `code.long-ska` has one rule for each thing
   that `fol-loop` does to a formula ([`Sound/README.md`](../Sound/README.md), point 4). A script finds, for
   each bell of the saved analysis, a tree with the shape of the formula that names the rule at each node. A
   Lean function walks the formula and the tree together, starting from the sock of the bell, and tests the
   condition of every rule on what it knows of the subject at that point. It is proved once, by hand, that a
   bell which passes the test has a nomm that runs as `+mink` runs its formula, on every subject that fits
   its sock. Lean's kernel then evaluates the test for each bell. If SKA had resolved a call to the wrong
   bell, or dropped a branch that can be taken, the test would give `false` and the file would not build.
3. **The nomm is run beside the Lean function.** The proof splits along the branches of the Lean function,
   and in each branch Lean's simplifier runs the nomm on the nouns of the arguments. For example, in the
   branch of `meetSure` where `a` is `[%none ~]` and differs from `b`, the Hoon test `?=(%none -.a)` is the
   nomm `[5 [1 %none] [0 24]]`. The simplifier computes it to 0 on the noun of `a`, takes the first branch of
   the `%6` and arrives at the constant `[%none ~]`, which is the noun of the function's value there. Where
   the Nock looks into an argument whose case is not known yet, the proof splits the argument into its cases.
4. **A call is replaced by the callee's link.** A run of a nomm takes a direct call straight to the callee's
   formula, on the subject that the caller built. That is the left side of the callee's link, so the call
   becomes the noun of the callee's value and nothing of the callee's Nock is run again. The callee's link
   asks that its context fits the callee's sock. Lean checks that by comparing what the two bells know. An
   arm of hoon.hoon, such as `+put:by`, has a link written by hand. A gate that an arm hands to `+roll` or
   `+turn` is a bell of its own with its own link, and the link of `+roll` takes it as an argument and
   speaks of a fold of the gate's Lean function over the list.
5. **Recursion becomes induction.** A gate that calls itself, as `+meet-sure` does, makes a direct call of
   its own bell on a smaller sample. The Lean function recurses at the same place, and the induction on the
   function gives the theorem itself for the smaller arguments. A trap `|-` inside an arm is a bell of its
   own with a link of its own, stated on the subject of the trap.
6. **The door `+comp`.** Its arms return `[x gen]`, so their Lean functions go from a state to a value and a
   new state. The link of such an arm is stated on the core of the door with the noun of the state in it. An
   induction hypothesis then holds at every state, so it applies at whatever state an earlier call has left.
7. **The trap of `+run`.** Its Lean function recurses on the nomm that is compiled, so its link is an
   induction on that nomm. Each case of the `?-` is a generated theorem of its own. This is by far the
   largest table of generated proofs.
8. **Written by hand.** A call of `+callee-compiled` in the middle of `+run` can start the compilation of
   another SCC, so the link of `+compile-scc` follows the Lean function's own induction over the SCCs and
   uses the link of the gate of `+run` at each member. `+rets-scc` goes into the SCCs of the callees in the
   same way, and its link is an induction on the depth of that descent. The gate of `+poke` is walked by
   hand down to what it calls. The arms `+eval-top`, `+eval-pole` and `+eval-mook` are outside the saved
   analysis, which starts at `+poke`, and their links are by hand, as are those of `+mink`, `+mook`, `+mock`
   and `+cue`.
9. **Sets and maps.** Where the Hoon keeps a set and the Lean function that `proofs/Sound` reasons about
   keeps a list, the link needs a function with the Hoon's data structure. `Restated/` defines one for each
   such arm and proves it equal to the other.
10. **The scripts are trusted for nothing.** A wrong saved analysis, a wrong link script or a wrong Lean
    function gives a file that Lean rejects, or a theorem about a function that the rest of the proof does
    not use.

## 3. Where to look

| for | open |
|---|---|
| one small table from end to end | `proofs/generated/Link/MeetSure/`: `Checked.lean` (the tests), `FirstFact.lean` (nomm against formula), `SecondFact/s6_meet_sure.lean` (the link) |
| point 2 | `Checker/Store.lean` (socks in Lean), `Walk.lean` (the walk), `Check.lean` and `Readable.lean` (what a passed test gives) |
| point 3, the tactics | `Support/SecondFactBase.lean` |
| the Lean type of each mold | `Molds/` |
| arms of hoon.hoon | `Hoon/` (the pill's Nock against Lean functions: lists, `+by`, `+in`, `+ju`, `+mink`, `+cue`), `Library/` (the same as links) |
| `+ska-poke` | `Analysis/`, `SccOf/` |
| what a caller holds (`+heft-sites`, `+held-graph`, the write of `held.long-ska`) | `Analysis/HeftSites.lean`, `Analysis/HeldGraphLink.lean`, `Analysis/AnaRestHelds.lean`, and the table `proofs/generated/Link/Held/` |
| the arms under `+run` | `Run/`, `RunShape/`, and the generated tables |
| `+compiled-mono`, `+compiled-nary`, `+compile-scc`, `+compile-unary` | `Compile/`, `Mono/` |
| `+rets-scc` and `+form-of` | `Compile/RetsSccLinkProved.lean` (the link), `Compile/RetsSccRun.lean`, `Compile/Forms.lean`, and the table `proofs/generated/Link/Forms/` |
| `+optimize` | `Optimizer/` |
| the gate of `+poke` | `Poke/GateNock.lean`, `Poke/GateLink.lean` |
| the compiler's core read as a state, the link of `+poke` | `State/` (`State/RetsReader.lean` reads `rets.cache` off the core) |
| the interpreter | `Interpreter/` |
| point 9 | `Restated/` |
| the link scripts and their documents | `proofs/generated/tools/linkgen/` |
