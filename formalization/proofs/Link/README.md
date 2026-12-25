# `proofs/Link`: the Nock of the pill computes the model

All paths below are relative to `formalization/`. The document of `proofs/Top` says where this directory
stands in the whole proof. This one explains what a theorem of this directory says, how the two generated
steps of its proof work, and what each subdirectory holds.

## 0. Summary

This directory proves that each arm of the compiler in the pill computes its Lean model function. Such a
theorem is called a link. The link of `+meet-sure`, for example, says that `+mink` on the gate of
`+meet-sure` with the sample `[a b]` returns `[%0 x]`, where `x` is the noun of `meetSure a b`.

Nearly every link is proved in two steps, and both are generated from the compiler's analysis of itself.
SKA in the pill analyses its own `+poke` and the result is saved. For each bell it holds the formula and
the `nomm` that SKA made of it.

1. The first step proves, for one bell at a time, that the bell's `nomm` means the same as the bell's
   formula. Lean has two interpreters: `minkR` runs a formula as `+mink` does, and `nommG` runs a `nomm`,
   taking each call that SKA resolved straight to the callee's formula. The first fact of a bell is the
   equation `minkR … formula = nommG … nomm` on every subject that fits the sock of the bell. It is not a
   general theorem about the two interpreters. It says that SKA translated this one formula correctly,
   and Lean's kernel checks it per bell by evaluating a test.
2. The second step proves that the run of the `nomm` on a gate built from typed arguments returns the noun
   of the model function's value. Lean's simplifier runs the `nomm` step by step beside the model. A call
   of another arm is replaced by that arm's link, and a recursive call is replaced by the induction
   hypothesis of an induction on the model function.

The second fact of an arm is its link. The links of the five things that `+poke` calls give the link of
`+poke`, which is the result that the final theorem takes from this directory.

A reader who wants only the idea can read sections 2 and 3. Sections 4 to 7 explain the two steps with the
real theorems of `+meet-sure` and `+sure-of`. Section 9 is the list of the subdirectories.

## 1. What is proved here

The proof keeps a Lean model of the compiler. A model function is a Lean function written by hand after the
Hoon of one arm, for example `meetSure : NeedOrd → NeedOrd → NeedOrd` for `+meet-sure`. The directories
`proofs/Sound` and `proofs/Total` prove that the model is right and that it terminates. Those proofs say
nothing about the pill until something ties the model to the Nock in the pill. This directory is that tie.

Its unit is the link. A link of an arm is a theorem of this form: the Nock of the arm in the pill, run on
the nouns of typed arguments, returns the noun of what the arm's model function returns on those
arguments. There are links for the arms of the compiler that a poke reaches and for the arms of hoon.hoon
that they call.

The links are put together from the leaves upward, and the directory ends in three results that the final
theorem uses.

1. The link of `+poke` itself, `PokeLinkAtRings` (`State/PokeLinkAtRings.lean`), from the links of the five
   things that `+poke` calls. The document of `proofs/Top` quotes it and reads it.
2. The links of the interpreter's arms. `top_iff`, `mook_iff` and `run_iff` (`Interpreter/Connect.lean`)
   say that `+eval-top` and `+eval-mook` of the pill return exactly what the model of the interpreter
   returns. `mock_iff` says the same for `+mock`.
3. The link of `+cue`, `cueLink` (`Hoon/CueLink.lean`).

## 2. How a link is stated

Here is a real link, the one of `+meet-sure`. It stands in
`proofs/generated/Link/MeetSure/SecondFact/s6_meet_sure.lean`.

    theorem «s6/meet-sure».link (lib : Lib) {ctx : Noun} (hctx : fits store meet_sure_context ctx) (a : NeedOrd) (b : NeedOrd) :
        ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C a.toNoun b.toNoun) ctx)) formula0
          = some (Tone.zero (meetSure a b).toNoun) := by

Read aloud, piece by piece:

1. `formula0` is a constant of the pill. It is the formula of the gate of `+meet-sure`, written out as a Lean
   noun in the same directory. `C h t` is the cell `[h t]` and `A n` is the atom `n`.
2. `a` and `b` are the arguments, and they are typed. `NeedOrd` is the Lean type of the mold
   `need-ordered`. The theorem holds for all of them.
3. `a.toNoun` is the noun of `a`. A function like `NeedOrd.toNoun`, which turns a typed value into its
   noun, is called an encoder. So `C a.toNoun b.toNoun` is the sample `[a b]`.
4. `ctx` is the context of the gate, which is its payload apart from the sample. The subject of the run is
   therefore the gate `[formula0 [a b] ctx]`.
5. `hctx` is the one thing asked of the context. The bell of `+meet-sure` has a sock, and the sock knows
   parts of the context, for example the batteries of the arms that `+meet-sure` calls. `meet_sure_context`
   is that part of the sock, and `fits store meet_sure_context ctx` says that the noun `ctx` fits it. Section 4
   explains the type behind this.
6. `minkR lib gul tr s f` is what `+mink` returns on the subject `s` and the formula `f`, with the scry
   gate `gul` and the trace `tr`. It is a Lean function (`proofs/Sound/Interpreter/MinkExec.lean`), and it
   has no value when the run does not end. The theorem holds for every `gul` and `tr`.
7. `some (Tone.zero x)` is the tone `[%0 x]`. So "returns the noun of" means: `+mink` ends, it ends
   without a crash and without a blocked scry, and its product is the noun of `meetSure a b`.

Three variations of this form occur.

1. A model function that can crash returns an `Option`, and the link is then stated where it returns. For
   example the link of `+sure-of` (`proofs/generated/Link/Inter/SecondFact/s6_sure_of.lean`) reads
   `∀ r, sureOfS sur.ned sur.lok less = some r → … = some (Tone.zero r.toNoun)`. Such a link is one-way:
   where the model returns, the Nock returns the same, and nothing is said where the model does not
   return. Where the final theorem needs to know that the Nock crashes too, that is proved apart
   (`pokeCrashes`, in `State/`).
2. An arm that calls an arm of hoon.hoon carries a hypothesis that the context holds the pill's library
   core at the axis where the arm reads it. `+sure-of` has `hl2 : slot? 65535 ctx = some Pill.layer2`.
3. A link that is proved by hand is often stated with `nock`, the Lean function for plain Nock
   (`proofs/Nock/`), in place of `minkR`. The two are exchanged by `nock_of_minkR` and `minkR_of_nock`.

## 3. Where the two generated steps come from

Nearly all links are generated: `proofs/generated/Link/` holds 623 files of them, one per arm, trap or
gate. Writing them by hand was not possible, and it is not needed,
because the compiler itself knows what each arm's Nock does: that is what SKA computes. The proof asks the
compiler in the pill to analyse its own `+poke`, and saves the answer in the file `pill/skadump.jam`, which
the documents call the dump. For each bell the dump has the formula and the `nomm` that SKA made of it, in
which every call that SKA resolved carries the bell of its callee.

The proof of a link then has two steps, and each is written by a script and checked by Lean.

1. The first fact is about Nock only: `+mink` on the arm's formula returns what a run of the `nomm` returns,
   on every subject that fits the sock of the bell.
2. The second fact ties the `nomm` to Lean: a run of the `nomm` on the gate built from typed arguments
   returns the noun of the model function's value. This is the link of section 2.

The names of the generated theorems end in `.runs_nomm` and `.link`.

The bells are grouped into tables, and each table is one directory under `proofs/generated/Link/`. The
directory `MeetSure/`, for example, is the table of `+meet-sure`, `+lax-out` and what they call, and it holds
these files.

| file | what it holds |
|---|---|
| `Store.lean`, `Table.lean` | the nouns that the table mentions, and its bells with their socks, formulas and certificates (section 4) |
| `Checked.lean` | the test of every bell, evaluated by Lean's kernel |
| `FirstFact.lean` | the first fact of every bell |
| `SecondFact/s6_meet_sure.lean` | the second fact, one file per arm, so that an edit of one arm rebuilds one file. This table proves the second fact of `+meet-sure` only; that of `+lax-out` is in the table `Inter` |
| `SecondFact/Common.lean`, `SecondFact.lean` | what the files of the arms share, and one file that imports them all |

A large table has the same parts split further, so that Lean builds them at the same time: the tests are
in files `Rows0.lean`, `Rows1.lean` and so on, and the first facts are in files under `FirstFact/`, which
`FirstFact.lean` imports.

The scripts are trusted for nothing. A wrong dump, a wrong script or a wrong model gives a file that Lean
rejects, or a theorem about a function that the rest of the proof does not use.

## 4. The first step: Lean checks the compiler's analysis of one arm

The first fact of `+meet-sure` is this theorem of `proofs/generated/Link/MeetSure/FirstFact.lean`:

    theorem «s6/meet-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/meet-sure/$».row.k x) :
        minkR lib gul t x (store.env «s6/meet-sure/$».row.f) = nommG lib gul t x «s6/meet-sure/$».nomm :=

It says: on every subject `x` that fits the sock of the bell, `+mink` on the formula of the bell equals
`nommG` on the `nomm` of the bell. Five words in it need a sentence each.

1. A table is a set of bells that Lean checks and proves together, written out as one directory under
   `proofs/generated/Link/`. `MeetSure` is the table of `+meet-sure`, `+lax-out` and what they call.
2. A row is one bell of a table. `«s6/meet-sure/$».row` has four fields: the sock of the bell (`k`), the
   number of its formula (`f`), its certificate (`c`) and its claim.
3. The noun store of a table, `store`, is a numbering of the nouns that the table mentions. `store.env i` is noun
   number `i`. The check works on the numbers, so that it never has to compare two large nouns.
4. Knowledge is the Lean form of a sock. It is the type `Knowledge` (`Checker/Store.lean`), with the cases
   `any` (nothing is known), `atom n`, `lit i` (the noun is noun number `i` of the store) and `cell a b`.
   The relation `fits st k y` says that the noun `y` fits the knowledge `k`:

       def fits (st : Store) : Knowledge → Noun → Prop
         | .any, _ => True
         | .void, _ => False
         | .atom n, y => y = A n
         | .lit i, y => y = st.env i
         | .cell a b, y => ∃ h t, y = C h t ∧ fits st a h ∧ fits st b t
         | .when i k, y => (∃ h t, st.env i = C h t) → fits st k y

5. `nommG lib gul t x n` (`Checker/Readable.lean`) runs a `nomm`. It follows the cases of the `nomm` as
   `+mink` follows the cases of a formula, with one difference that matters: a call that SKA resolved to
   the bell `b` is run as `+mink` on the formula of `b`, with no look at the noun that the formula
   computes at run time.

The theorem is true because SKA's analysis of this bell was right. Lean does not assume that. It checks
it, in the following way.

The relation `Annot lib code P f n` (`proofs/Model/Ska/NommSem.lean`) says that the `nomm` `n` stands for the
formula `f` on the subjects in the set `P`. It has one rule for each thing that SKA does to a formula. For
example the rule `direct` allows a `[2 b c]` to become a call of the bell `bl` when, on every subject of
`P`, the formula `c` returns the formula of `bl` and `b` returns a noun that fits the sock of `bl`. The
rule has a third condition, about the sock `a` in the info of the call (`[%2 p q ~ bl key a]`): what `b`
returns fits `a` in the strict reading, `FitsStrict` (`proofs/Model/Ska/Sock.lean`), in which every cell
of the cape claims a cell. The `nomm` that the checker builds from a certificate writes the sock that
knows nothing there (`Sock.dunno`, `nommOf` of `Checker/Walk.lean`), so the condition holds of it at once.

A certificate is a tree with the shape of the formula that names, at each node, the rule that applies. The
script `check.py` finds the certificates from the dump. The Lean function `chk` (`Checker/Walk.lean`)
walks a formula and a certificate together, starting from the sock of the bell, and tests the condition
of every rule on what it knows about the subject at that point. A claim is what a row states about its own
product. `chk` uses the claim of the callee at a call, and it tests each row's product against the row's
own claim, so no claim is taken on trust.

Three theorems about `chk` carry the weight, and they are proved once, by hand.

1. `chk_annot` (`Checker/Check.lean`): if `chk` accepts a row, then the `nomm` of its certificate has
   `Annot` for the row's formula on the subjects of the row's sock.
2. `annot_run` (`Checker/Readable.lean`): a `nomm` with `Annot` for `f` runs under `nommG` as `+mink` runs
   `f`.
3. `link_run` (same file): the two together, for one row of a table that passes.

In a table the test is then one line per row, which Lean's kernel evaluates
(`proofs/generated/Link/MeetSure/Checked.lean`):

    theorem row0_checked : rowOK (store.vars base) table fuel base row0 = true := by kernel_rfl

and the first fact of the row is `link_run` applied to it. So the kernel has checked, for this bell, that
the compiler analysed its own code correctly. If SKA had resolved a call to the wrong bell, or dropped a
branch that can be taken, `rowOK` would be `false` and the file would not build.

## 5. The second step: a run of the `nomm` beside the model function

The second fact is proved by running the `nomm` step by step on the gate of section 2 and following the
model function at the same time. The script `secondfact.py` writes the proof. For `+meet-sure` it is the
following seven lines, shortened here where a line repeats the list of definitions of the line before
(the file has them in full).

      fun_induction meetSure a b <;> intros
      all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, meetEnd, consOrd])
      all_goals (try rw [meet_sure_runs_nomm lib _ _ (by prove_fits)])
      all_goals (try link_simp [«s6/meet-sure/$».nomm, formula0_fold, formula1_fold, NeedOrd.toNoun, …])
      link_rounds 40 (any_goals (first | link_simp [… the same list …] | (link_peek <;> …)))
      all_goals (link_tail 25000 ((repeat' split) <;> simp_all [… the same list …]))
      all_goals (try grind)

Every generated proof has these parts in this order. (`link_norm` on the second line only brings the
hypotheses of each branch into the form that the later lines expect.)

1. `fun_induction meetSure a b` splits the goal along the branches of the model function. `meetSure` has
   one branch for `a = [%none ~]`, one for `a = [%this ~]`, and so on, and the goal is proved once for
   each.
2. `rw [meet_sure_runs_nomm …]` uses the first fact: the run of the formula becomes a run of the `nomm`. The
   first fact asks that the subject fits the sock, and the tactic `prove_fits` proves that for the gate at
   hand from `hctx`.
3. `link_simp` runs the `nomm`. It is Lean's simplifier with the equations of `nommG`, the encoders of the
   arguments, and the definitions of the model functions that the arm uses. For example, take the branch
   in which `a` is `[%none ~]` and differs from `b`. The Hoon test `?=(%none -.a)` is the `nomm`
   `[5 [1 %none] [0 24]]`. The simplifier computes it on the noun of `a` to `0`, takes the first branch
   of the `%6`, and arrives at the constant `[%none ~]`, which is the noun of `NeedOrd.none`, the model's
   value in that branch.
4. `link_peek` handles the places where the Nock looks into an argument whose constructor is not yet known.
   It splits the argument into its cases, and the simplifier goes on in each.
5. The last lines close what is left by case splits on the model's side.

The tactics are defined in `Support/SecondFactBase.lean` and the files beside it.

Besides the dump, the script reads the header of the arm in the Hoon (`|=  [a=need-ordered
b=need-ordered]`) to find the arguments and their molds. For each mold it needs the Lean type and the
encoder. They are written by hand in `Molds/` and named in the files `molds*.txt`, one mold entry per
mold. What the script cannot derive for an arm is written in the files `spec*.txt`, one spec entry per
arm. The document `proofs/generated/tools/linkgen/tables.md` shows real entries.

## 6. How a call of another arm becomes an application of its link

A run of a `nomm` reaches calls. Because of the way `nommG` runs a resolved call (section 4, word 5), the
goal at that point contains `minkR lib gul t s' formula7`, in which `formula7` is the formula of the callee and
`s'` is the subject that the caller has built. That is the left side of the callee's link. So the call is
replaced by the noun of the callee's model value, and the run goes on. Nothing of the callee's Nock is
run again.

For example `+sure-of`, in the table `Inter`, is

    ++  sure-of
      |=  [sur=sure-ordered less=cape]
      ^-  need-ordered
      (lax-out sure:(inter1-to-inter2 [sur ~] less) |)

and its generated proof begins by stating the links of its two callees at its own context:

    have h_lax_out : ∀ (ned : NeedOrd) (w : Bool) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C ned.toNoun (flag w)) ctx)) formula7
            = some (Tone.zero (laxOut w ned).toNoun) :=
        fun ned w gul tr => «s6/lax-out».link lib (ctx := ctx) (by prove_fits!) ned w  gul tr

The step `by prove_fits!` proves the callee's hypothesis `hctx`: the context of `+sure-of` fits what the bell
of `+lax-out` knows of its context. Here both arms stand in the same core, so the callee is called on the
caller's own context, and Lean checks the fit by comparing the two pieces of knowledge. When the run of
`+sure-of` reaches the call, the simplifier rewrites with `h_lax_out`.

Three kinds of callees occur.

1. An arm of the compiler, as above. Its link is generated, in the same table or in another one.
2. An arm of hoon.hoon, such as `+put:by` or `+weld`. Its link is written by hand, once, in `Library/`,
   on top of the proofs of `Hoon/` about the pill's hoon.hoon. The file `registry-lib.txt` beside the
   scripts tells `secondfact.py` the name of each.
3. A gate that the arm builds and hands to `+roll`, `+turn` or `+rep:by`. The gate is a bell of its own
   with a row of its own, and it gets a link of its own. The link of the library arm (for example
   `roll_link`) takes the link of the gate as an argument, and its conclusion is stated with a fold of the
   gate's model function over the list.

## 7. How recursion becomes induction

A run of a `nomm` by the simplifier ends only if the `nomm` has no loop. Loops are handled by induction on
the Lean side, in one of four ways.

1. A gate that calls itself. `+meet-sure` calls `$(a (hed-need-ord a), b (hed-need-ord b))`. In the
   `nomm` this is a resolved call of the arm's own bell, so the goal contains `minkR … formula0` on a gate with
   a smaller sample. The model function `meetSure` recurses at the same place, and `fun_induction`
   provides, in that branch, the theorem itself for the smaller arguments as an induction hypothesis. The
   call is replaced by it exactly as a call of another arm is replaced by that arm's link.
2. A trap inside an arm (`|-`). The trap is a bell of its own, with a name like `s6/comp/$/kern/$/^0` in
   the tables. It gets a link of its own, stated on the subject of the trap with the pushed variables as
   typed arguments and proved by induction on its model function. The link of the arm then uses the link
   of its trap as it would use a callee's.
3. An arm of a door with state. Most of the code emission lives in the door `+comp`, whose sample `gen` is
   the state. The model functions of its arms are functions from a state to a value and a new state. The
   link of such an arm is stated on the door's core with the noun of the state in it, and it returns the
   noun of the value with the noun of the new state. An induction hypothesis then has the state as a
   quantified variable, so that it applies at whatever state an earlier call has left.
4. The trap of `+run`. This is the loop that walks the `nomm` being compiled, and its model function
   recurses on that `nomm`. Its link is proved by `induction nomm`, and the proof of each case of the `?-`
   (`%0`, `%1`, `%2` with a known callee, and so on) is a generated theorem of its own. The table is
   `RunTrap`, and it is by far the largest: its links are `«s6/comp/$/run».link` for `mono` not set and
   `«s6/comp/$/run@mono».link` for `mono` set.

Some inductions are not over one model function and are written by hand. The largest is in `Compile/`:
`+compile-scc` compiles a strongly connected class of bells, and a call of `+callee-compiled` in the
middle of `+run` can start the compilation of another class. The proof follows the model's own induction
over the classes, and uses the generated link of the gate of `+run` at each member.

## 8. What is written by hand, and why

1. The checker (`Checker/`). It is proved once, and every table uses it.
2. The arms of hoon.hoon (`Hoon/`, `Library/`). They are used everywhere, so each has a hand-written model
   and a hand-written link. For example `Hoon/TreapMap.lean` holds the maps of `+by` as a Lean type with
   their laws.
3. The interpreter (`Interpreter/`): `+eval-top`, `+eval-pole`, `+eval-mook`, and with them `+mink`,
   `+mook` and `+mock` of hoon.hoon. The arms `+eval-…` are outside the dump, which starts at `+poke`.
4. The gate of `+poke` (`Poke/`). The link scripts do not produce this link, so the Nock of the gate is
   walked by hand down to its five callees.
5. Model functions in a second form (`Restated/`). Where the Hoon keeps a set as a set and the model of
   `proofs/Sound` keeps it as a list, a link needs a function with the Hoon's data structures. Each file
   defines one and proves it equal to the model.
6. The state (`State/`): the reading of the compiler's core as a state of the model, which the document of
   `proofs/Top` calls the bridge, and the invariants that the links assume.

## 9. The subdirectories

| directory | files | what it holds |
|---|---:|---|
| `Checker/` | 11 | The first step: the noun store and knowledge (`Store.lean`), certificates and the walk `chk` (`Walk.lean`), its soundness (`Check.lean`, `FuelSame.lean`), the test of a table (`Table.lean`), and the first fact as an equation (`Readable.lean`). |
| `Support/` | 24 | What every generated proof of the second step imports: the tactics (`SecondFactBase.lean`), the library links in the form the scripts use (`StdLib.lean`), and the statement forms for arms of a door with state. |
| `Molds/` | 23 | The Lean type and the encoder of each mold that occurs in a gate header, one file per group of molds (`Straight.lean`, `Nomm.lean`, `Sock.lean`). |
| `Hoon/` | 51 | Arms of the pill's hoon.hoon against hand-written models: lists, `+by`, `+in`, `+ju`, bit arithmetic, `+mink`, `+cue`. |
| `Library/` | 36 | The same library arms as links in the form of section 2, one file per core of the library, and the library `libP` that the model of the interpreter uses. |
| `Restated/` | 40 | Model functions restated with the Hoon's data structures, each with its equation to the model. |
| `Interpreter/` | 21 | The links of the interpreter's arms, and `Connect.lean`, which states `Top`, `Mook`, `Run` and `Mock` of `core/Statement.lean` through the model. |
| `Analysis/` | 79 | The link of `+ska-poke`: `+ska-callgraph` with the loop of the analysis, `+tarjan`, the baking half, `+register-fast`, `+ska-cole-update`. |
| `SccOf/` | 9 | The link of `+scc-of`. |
| `Run/` | 46 | Hand-written facts that the generated links of the arms of `+run` need: the gates of its folds, the soft calls, the statement of the gate of `+run`. |
| `RunShape/` | 5 | The link of `+run-shape`. |
| `Compile/` | 78 | The links of `+compiled-mono` and `+compiled-nary`: the induction over the classes of `+compile-scc`, the member steps, `+callee-compiled`. |
| `Mono/` | 14 | The link of the trap of `+compile-unary`, the two generated links of the gate of `+run` in the form that `Compile/` asks for, and the two closed links `compiledMonoLinkAtRings` and `compiledNaryLinkAtRings` (`CompiledLinksProved.lean`). |
| `Optimizer/` | 21 | Hand-written facts for the links of `+optimize` and its five passes. |
| `Poke/` | 13 | The walk of the gate of `+poke`, the link of `+optimize` as `+poke` calls it, and the `%fast` branch. |
| `State/` | 21 | The bridge between the compiler's core and the state of the model, the invariants of the cores, and the link of `+poke` (`PokeLinkAtRings.lean`). |

The generated files are not here. They are under `proofs/generated/Link/`, one directory per table, and
the scripts that write them are under `proofs/generated/tools/linkgen/`, each with its own document.

## 10. The order to read in

1. `proofs/generated/Link/MeetSure/SecondFact/s6_meet_sure.lean` and `proofs/generated/Link/MeetSure/FirstFact.lean`, for one
   small table from end to end.
2. `Checker/Store.lean` for knowledge, then the head of `Checker/Walk.lean` for the walk.
3. `Support/SecondFactBase.lean` for the tactics of the second step.
4. `Poke/GateNock.lean` and `Poke/GateLink.lean` for a hand-written walk of a gate.
5. `State/PokeLinkAtRings.lean` for the link of `+poke`, which is where the document of `proofs/Top`
   takes over.

## 11. What was checked and what was not

1. Every line of every indented quote of Lean was searched for, exactly as it is written, in the
   hand-written files and in the two generated tables that the examples come from
   (`proofs/generated/Link/MeetSure` and `proofs/generated/Link/Inter`). All were found except three lines of
   the proof quoted in section 5, which this document shortens and says so there. The quote of the Hoon
   of `+sure-of` was compared with `desk/lib/nock-compilation.hoon` by eye.
2. Every path named exists, and the file counts of section 9 were counted in the tree.
3. Not checked in this pass: sections 4 to 7 describe how the two generated steps work. They were
   written from the scripts, from the files of `Checker/` and `Support/` and from the generated files of
   the examples, and they were not compared with those sources again after the layout of the generated
   tables changed (section 3 has the layout as it is now).
4. This document does not check that every model function has a link. The final theorem has no
   hypothesis, which could not be so if a model function that the proof uses had no link.
