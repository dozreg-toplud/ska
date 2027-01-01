# `Model`: the arms of the compiler as Lean functions

This page continues section 2 of [`Top/README.md`](../Top/README.md): "every arm of `nock-compilation.hoon`
is written once more as a Lean function, by hand, after the Hoon". This directory holds those functions for
the code emission, which is `+run` and the arms of `+comp` around it, with the Lean types of the Hoon types.
It holds definitions and almost no proofs.

## 1. What is here

1. A Lean type for each Hoon type and a Lean function for each arm. For example `Need` is written after
   `+$  need` and `fromSure` after `+from-sure` (line 7226), both in `Ska/CompModel.lean`.
2. The main definition is the Lean function of `$` of `+run`. It is `runLCS2` (`Ska/SccLoopSoft2.lean`) for
   `mono` `|` and `runLCHR` for `mono` `&`.
3. None of these functions is trusted. `proofs/Link` proves of each that the pill's Nock of the arm computes
   it, and a function that differs from its arm has no such proof. `proofs/Sound` and `proofs/Total` prove
   what the functions do. The final theorem is stated with the definitions of `core/` only.

## 2. How an arm is written

1. **A crash is `none`.** Where the Hoon crashes (`!!`, `?>`, `?<`, a `got` on a missing key), the Lean
   function gives `none`. It does not say why the Hoon crashed, and the traces of `~|` are not kept.
2. **A crash inside a library arm counts.** `+from-sure` runs `(peg axe x)` over the looks of its sample, and
   `(peg axe 0)` crashes. So `fromSure` starts with the test "no look is 0", which has no line of its own in
   the Hoon. A Lean function that returned where the Hoon crashes would have a false link.
3. **`gen` is threaded as a state.** An arm of `+comp` that returns `[x gen]` is a function from a state to a
   value and a new state, or to `none`. Lean's `do` notation writes it step by step as `=^` does. For
   example `+emit` (line 7219) is `=^  o  gen  oo` and then `[o (emir o blob)]`. Its Lean function is
   `let o ← oo`, `emir o b`, `pure o`.
4. **Atoms of every aura are natural numbers.** A register `@uvre`, a label `@uwoo` and an identifier `@uxid`
   are plain numbers.
5. **A trap is a recursive function.** Lean accepts a recursive function only when it sees that it ends.
   Where the recursion is on a part of the argument, Lean sees that itself. Elsewhere the definition names
   what gets smaller. For example the trap at the end of `+from-sure` replaces `axe` by `(mas axe)`. Where
   nothing simple gets smaller, the function takes a fuel, a number that counts the turns down and gives
   `none` at zero. That such a loop of the Hoon ends is then a theorem of `proofs/Total`.
6. **Sets and maps are abstract.** A `(set @)` is any type with the operations and laws of `+in`, and a
   `(map @ T)` any type with those of `+by`. The links use treaps whose nouns are the nouns of `+in` and
   `+by`.
7. **Jet hints and prints are dropped.** `~%`, `~/` and the `print-comp` calls have no counterpart.

## 3. Where to look

| for | open |
|---|---|
| `cape`, `sock`, `bell`, `need-ordered`, the ops and blocks | `Ska/Types.lean` |
| `nomm`, the run of a nomm as a program, the invariant of `code.long-ska` | `Ska/NommSem.lean`, `Ska/NommA.lean` |
| `need`, `sure`, `gen`, the small arms of `+comp` | `Ska/CompModel.lean` |
| lazy needs, `+copy`, `+split`, `+into`, `+kerf`, `+mede`, `+past` | `Ska/CompLazy*.lean`, `Ska/MedeSpec.lean` |
| `$` of `+run` | `Ska/SccLoopSoft*.lean` (`mono` `\|`), `Ska/CompRunLC*.lean` (`mono` `&`), `Ska/CompCall.lean` (what the case `%2` reads) |
| the shape of a product: `rets`, `form`, `+form-of`, `+rets-scc` | `Ska/Rets.lean` |
| a product in parts in the code: `+callee-rets`, `+spread`, `+whole-of`, `+conv`, `+soft-back`, the goal `%done` | `Ska/CompRets.lean`, `Ska/RtlBehind.lean` (where a `%rtl` may stand) |
| soft calls, `+soft-emit`, `+soft-done` | `Ska/CollapseSpecSoft.lean`, `Ska/SccLoopSoftTry.lean`, `Ska/SccLoopSoftFin.lean` |
| `+run-shape`, `+meet-sure` | `Ska/RunShape.lean`, `Ska/ShapeCollapse.lean` |
| the `$lore` of a subject, `+msg-need-ord` with it, `+full-ord`, `+held-out` | `Ska/Lore.lean`, `Ska/ShapeCollapse.lean` |
| `member` and `finish` of `+compile-scc-in` and their arms | `Ska/Member*.lean`, `Ska/BakeNeed.lean`, `Ska/CoerceLazy.lean` (with `+whole-pre`), `Ska/CoerceSoft*.lean`, `Ska/ToStraight.lean` |
| `+mink` with a fuel, one op of compiled code as `+eval-pole` runs it | `Ska/Mink.lean`, `Ska/Interp.lean` |
| `+by` and `+in` on nouns and as treaps, `+mug`, `+peg` | `Hoon/` |
| the analysis (`fol-loop`, `+analyze`, `+know`, `+tarjan`) | `proofs/Sound/Analysis` |
| what a caller holds (`+heft`, `+heft-konst`, `+heft-sites`, `+cut-held`, `+held-graph`), the write of `held.lon` | `proofs/Sound/Analysis/HeldGraph.lean`, `HeldPoke.lean` |
| the sweeps and the final pass of `+compile-scc-in` | `proofs/Sound/Compile/FinEnvDef.lean` |
| `+optimize` and its passes | `proofs/Sound/Optimizer` |
| `+poke`, `+scc-of`, `+compiled-mono`, `+compiled-nary` | `proofs/Total` |
| `+eval-top`, `+eval-blob`, `+eval-mook`, `+mook`, `+mock` | `proofs/Sound/Interpreter` |
