# `proofs/`: the directories

The proof sketch is [`Top/README.md`](Top/README.md). Read it first. This page only says which directory
holds which part. Every directory has a sketch of its own.

| directory | what it proves | sketch |
|---|---|---|
| `Top/` | `ska_full_of_checks`: the statement of `core/Statement.lean` from the hypothesis `Top.PillChecks` (no assertion of the interpreter fires on the code of the compiler) and the results of the directories below | [`Top/README.md`](Top/README.md) |
| `Link/` | the Nock of each arm in the pill computes the Lean function written after the arm's Hoon | [`Link/README.md`](Link/README.md) |
| `generated/` | the files that the scripts write: the pill as Lean nouns, and the proofs of `Link/` for single arms | [`generated/README.md`](generated/README.md), [`generated/tools/README.md`](generated/tools/README.md) |
| `Model/` | nothing: it holds the Lean types and functions written after the Hoon | [`Model/README.md`](Model/README.md) |
| `Sound/` | the code that a poke answers with computes what `+mink` computes, and so do `+eval-top` and `+eval-mook` | [`Sound/README.md`](Sound/README.md), [`Sound/Run/README.md`](Sound/Run/README.md) |
| `Total/` | a `%full` poke returns, and the invariant of the compiler's state that every poke keeps | [`Total/README.md`](Total/README.md) |
| `Nock/` | Nock as a function that a proof can run, equal to the relation of `core/Nock.lean` | [`Nock/README.md`](Nock/README.md) |

The Lean functions are not trusted. A function that was written wrongly has no proof in `Link/`, and the
statement in `core/` does not mention them.

The Hoon of the compiler is `desk/lib/nock-compilation.hoon` at the root of the repository. A line number in a
sketch is a line of that file in the same tree.
