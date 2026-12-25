# `proofs/`: the directories, in the order of the argument

This page is the index of the proof. It says in which order to read the seven directories, what each one
proves, and which statement the next one takes from it. Every directory has a document of its own, a proof
sketch named `README.md`, and this page ends with the list of them. All paths below are relative to
`formalization/`.

## 1. What is proved, and the idea of the proof

The statement is `Formalization.Ska.Full` of `core/Statement.lean`. It speaks about the Nock inside the pill
`pill/steel.pill` and about nothing else: the pill builds one core, the compiler and the interpreter in that
core agree with Nock, and a compile always returns. The final theorem is `ska_full : Ska.Full` in
`proofs/Top/Full.lean`. It has no hypothesis.

The proof puts a Lean model between the pill and Nock. A *model function* is a Lean function written by hand
after the Hoon of one arm of the compiler. For example `meetSure : NeedOrd → NeedOrd → NeedOrd` is the model
function of the arm `+meet-sure`. A *link* is a theorem which says that the Nock of an arm in the pill
computes the model function of that arm. The link of `+meet-sure`, for example, says that running the gate of
`+meet-sure` on the sample `[a b]` returns the noun of `meetSure a b`. With the links, a fact proved about
the model functions is a fact about the Nock of the pill. So the proof has three parts: the links, the proof
that the model compiles correctly, and the proof that the model always returns.

No model function is trusted. A model function that was written wrongly has no provable link, and the final
theorem does not mention the model at all.

## 2. The directories

The order below is the order of the argument, from the tools to the final theorem.

1. **`Nock/`: Nock in a form that a proof can run.** `core/Nock.lean` states Nock as a relation, `Nock s f p`,
   which cannot be computed with. This directory defines a function `nock s f` and proves
   `nock_eq_some_iff_spec : nock s f = some p ↔ Nock s f p` (`SpecEquiv.lean`). It has no theorem about the
   compiler. What the next directories take from it: every link is stated with `nock`, and this theorem
   turns such a statement into a statement about the Nock of `core/`.

2. **`Model/`: the model functions.** Definitions and almost no proofs: the Lean types written after the
   Hoon types (`Need`, `Sock`, `Bell`, `Blob`) and the model functions of the arms that emit code, of which
   the largest is `runModel`, the model function of `+run`. What the next directories take from it: the
   links of `Link/` have these functions on their right side, and the theorems of `Sound/` and `Total/` are
   about them.

3. **`generated/`: the pill as Lean nouns, and the links of single arms.** Nothing here is written by hand.
   `generated/Pill` holds the pill as named nouns and the proof that `cue` of the pill's number gives them.
   `generated/Link` holds, for each arm of the compiler, the link of that arm, for example
   `«s6/meet-sure».link` for `+meet-sure`. The scripts that write these files are in `generated/tools`. Lean
   checks every generated file like any other file, so no script is trusted. What `Link/` takes from it: the
   link of every arm that is not written by hand, which is nearly all of them.

4. **`Link/`: the Nock of the pill computes the model.** The hand-written half of the links: the checker
   and the tactics that the generated files use, the links of the arms of `hoon.hoon` that the compiler
   calls (maps, sets, `+cue`, `+mook`), and the links that need an induction of their own, such as the one
   of `+compile-scc-in`. Its main result is the link of `+poke`, `PokeLinkAtRings`
   (`Link/State/PokeLinkAtRings.lean`): on a core that holds a compiler state, the Nock of `+poke` returns
   the nouns of what the model function of `+poke` returns. What `Top/` takes from it: this link, which
   gives the premise `pokeModel` of the assembly, the three premises about the library (`libSlam`,
   `libFormat`, `mookFormat`), and the link of `+cue`.

5. **`Sound/`: the model compiles correctly.** Whenever the model function of `+poke` returns code, that
   code, run by the model of the interpreter, computes what Nock computes on the formula, and it returns
   only when Nock does. That the poke returns is not proved here but in `Total/` (item 6). The
   subdirectories follow the compiler: `Analysis` (the analysis of a formula), `Run` (the code that `+run`
   emits), `Compile` and `Converse` (from `+run` to the code in the cache, in the two directions),
   `Optimizer` (`+optimize` keeps what the code computes), `Interpreter` (from the code to `+eval-top`).
   The main theorem is `soundOptC` (`Sound/MainTheorem.lean`). What `Top/` takes from it: `soundOptC` is
   the premise `contract` of the assembly, and the facts that the first state of the compiler has the
   invariant of the proof and that a `%fast` poke keeps it are the premises `invStart` and `invKept`.

6. **`Total/`: the model always returns.** A `%full` poke on a formula that is a cell returns from every
   state that the compiler can reach: no arm on the way crashes and every loop on the way ends. The main
   theorem is `fullAnswersI` (`Total/DirePoke.lean`). The directory also proves that the code which `+run`
   leaves has the shape that `+optimize` assumes, for example that every register is written at one place
   (`walkGivesOptimizerInput`, `walkGivesOptimizerInputMono`). What the others take from it: the premise
   `halting` of the assembly comes from `fullAnswersI`, and `soundOptC` of `Sound/` has the two shape facts
   as its two premises, which `Top/` fills in.

7. **`Top/`: the final theorem.** `Assembly.lean` derives the five parts of `Full` from eight premises about
   a model of the poke. `FromPokeModel.lean` gives seven of the eight from the theorems of `Sound/`,
   `Total/` and `Link/Library`, and `Full.lean` gives the eighth from the link of `+poke` and states
   `ska_full`.

The imports do not follow this order strictly. For example `Sound/` reads two theorems of `Total/`, and
`Total/` reads the definitions of the interpreter in `Sound/`. Lake finds the build order by itself, and
`lake build proofs.Top.Full` builds everything that the final theorem needs.

## 3. Where to start reading

1. `core/Statement.lean`, which is the whole statement and is short.
2. `proofs/Top/README.md`, sections 1, 3 and 7. That document follows the final theorem from its one line
   down to the statement and names, for every fact the line uses, the directory that proves it.
3. Then the document of the directory of interest. Each starts with a summary of about half a page: what is
   proved, the main theorem quoted from the source, where its premises come from, and where to start
   reading the files. Each ends with a section that says what in the document was compared with the sources
   and what was not.

## 4. The documents

| directory | document | Lean files |
|---|---|---|
| `Top/` | [`Top/README.md`](Top/README.md) | 3 |
| `Nock/` | [`Nock/README.md`](Nock/README.md) | 14 |
| `Model/` | [`Model/README.md`](Model/README.md) | 63 |
| `Link/` | [`Link/README.md`](Link/README.md) | 492 |
| `Sound/` | [`Sound/README.md`](Sound/README.md), and [`Sound/Run/README.md`](Sound/Run/README.md) for its largest subdirectory | 688 |
| `Total/` | [`Total/README.md`](Total/README.md) | 212 |
| `generated/` | [`generated/README.md`](generated/README.md), and [`generated/tools/README.md`](generated/tools/README.md), which lists the scripts and the document of each | written by the scripts |

The Hoon of the compiler is `desk/lib/nock-compilation.hoon` at the root of the repository. Where a document
cites a line of it, the number is a line of that file as it stands in the same tree as the document.
