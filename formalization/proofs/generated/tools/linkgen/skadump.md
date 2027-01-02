# skadump: the compiler's analysis of its own code, saved as a file

Files: `skadump.hoon` (the Hoon that is run), `skadump.sh` (the script that runs it), and the result
`pill/skadump.jam`. All paths below are relative to `formalization/`, and the two tool files stand in
`proofs/generated/tools/linkgen/`.

## 1. What it is for

The proof has to say what the Nock of each arm of the compiler computes. An arm's Nock is a formula full
of calls of the form `[%2 ...]`, and a formula alone does not say which arm such a call reaches. SKA
answers exactly that question. For a formula and a sock of its subject, which together make a bell, it
produces a `nomm`, in which every call that it could resolve carries the bell of its callee.

So the proof does not redo the analysis in Lean. It asks the compiler in the pill to analyse the compiler
in the pill, saves the answer, and then checks the answer. `skadump` is the part that asks and saves. The
saved answer is called the dump in the rest of the documents.

For example, the dump says that the body of `+ska-poke`, on a subject in which the library core is known,
calls `+ska-callgraph`, `+prune-callgraph` and `+bake-graph` among others. Each of them is a bell in the
dump with its own `nomm`.

## 2. What is analysed

`skadump.hoon` is one Hoon expression. Its subject is the library core of the pill, which is the core
that has `+poke` at axis 23. It calls

    (ska-poke [bus fol] *long-ska ~ 0)

with these arguments.

1. `fol` is `[9 2 10 [6 0 3] 9 23 0 2]`. On a subject `[core ovo]` this formula is the call `(poke ovo)`:
   it pulls the arm at axis 23 of the core, puts `ovo` into the sample, and slams the gate.
2. `bus` is the sock `[[[& & & & | &] |] [dat 0]]` of that subject. The cape says that the core is known
   except for its part at axis 62, and that the ovum is not known. Axis 62 is the state of the compiler,
   the `=|  state` four payloads down. `dat` is the core with a zero at axis 62, as the normal form of a
   sock asks for the parts it does not know.
3. `*long-ska` is the empty saved state of the analysis, and `~` is the empty set `hot` of jet
   registrations. The last argument, `0`, is the fuel of a fold, which the end of this section explains.

So the root of the analysis is "one poke of the compiler, on any ovum, from any state". That is the whole
of what the final theorem speaks about, and for this reason every arm that the proof needs is reached
from this one root.

The last argument is the fuel of a fold, and the script passes 0, so the analysis of the dump folds no
call. The compiler on a ship passes `ev-fuel`, and its analysis of the same root replaces some calls by
the nouns they compute. The dump does not have to be that analysis. It is a hint about the Nock of the
pill, as section 5 explains, and an analysis without folds describes the same Nock with a call in each
place where the other has a constant. The checker has a rule for every node of such a `nomm`, and it
would need a new rule for a folded call.

## 3. What is in the dump

`+ska-poke` returns the root bell and a `long-ska`. The dump is the jam of five things taken from the
result:

    [root code calls memo vars]

1. `root` is the bell of the call `(poke ovo)` above.
2. `code` is the map from each bell to its `nomm` and its two flags `pure` and `total`.
3. `calls` is the map from each bell to the set of bells it calls.
4. `memo` and `vars` are saved with the rest and no later step reads them.

The numbers of the committed dump, by `dumpstat.py pill/skadump.jam pill/steel.pill`: 1,955 bells with
1,424 different formulas, 251,593 nodes of `nomm`, 7,669 calls with a known callee, 7 calls without one,
and 51 `%mean` hints with a known trap. No bell names a callee that is missing from `code`. The file has
1,661,693 bytes.

There are more bells than formulas because one formula is analysed once for each different knowledge of
its subject. For example, the body of `+turn` has 68 bells, because the compiler calls `+turn` with many
different gates and the analysis knows each of them.

## 4. How the script runs it

`skadump.sh PILL TEST.hoon OUT.jam [seconds] [binary]` takes nothing but the pill as input. The compiler
that does the analysis is the one in the pill, and so is the Hoon compiler that compiles
`skadump.hoon`. The steps are these.

1. The script writes one file that holds the bytes of the pill followed by the text of `skadump.hoon`,
   and a short Hoon expression that takes that file apart again.
2. That expression cues the pill and takes its trap (axis 14 of the pill). It checks that the battery of
   the trap is the formula it expects, because the next two steps read parts of the trap by axis.
3. It takes the type of the library core from axis 12 of the trap, where the pill keeps it, and the
   library core itself as the tail of what the trap produces.
4. It compiles the text of `skadump.hoon` against that type with `+mint`, and the harness runs the
   compiled formula on the library core.
5. `skadump.hoon` cannot write a file, so it prints. It prints the size of the jam in bytes, the `+shax`
   of the jam in two halves, and the jam itself in pieces of 1024 bits, each as a line `[%c 0x...]`.
6. The script collects the pieces, cuts them to the printed size, computes the SHA-256 of the bytes, and
   compares it with the printed `+shax`. It writes `OUT.jam` only when they are equal.

The harness is a build of the runtime that evaluates one Hoon gate on one sample and prints what the gate
prints. It is the binary `nct`, and it is NOT in the repository: the script takes its path from the
environment variable `SKA_NCT`, or from its fifth argument (see the document of the harness, `proofs/generated/tools/harness.md`,
for how to build it). The harness evaluates the gate twice, and
the script keeps the prints of the first evaluation.

The command, from `formalization/`:

    proofs/generated/tools/capped.sh -m 8G bash proofs/generated/tools/linkgen/skadump.sh pill/steel.pill \
        proofs/generated/tools/linkgen/skadump.hoon OUT.jam

A run on the committed pill takes 20 seconds and reproduces the committed dump byte for byte (measured:
`sha256sum OUT.jam pill/skadump.jam` gives
`afaf5cbeacc08e3438c23fe5fc02bfc83cee49ceab481f0be4a04942ef686283` twice).

## 5. Why the dump does not have to be trusted

Nothing in the proof assumes that the dump is right. The dump is a hint, and Lean checks every part of it
that a theorem uses. The path from the dump to a theorem has three steps.

1. `check.py` reads the dump. For each bell it walks the formula and the `nomm` side by side and writes
   down which rule justifies each node. The list of rules for one bell is called a certificate.
2. `firstfact.py` writes the bells that a proof needs, with their certificates, as Lean data. Such a file is
   called a table, and one bell in it is a row.
3. The checker in `proofs/Link/Checker/` is a Lean function that tests a table, and a Lean theorem about
   that function: if the test passes, then the `nomm` of every row runs exactly as `+mink` runs the row's
   formula, on every subject that fits the row's sock. Lean's kernel evaluates the test on each table.

So a wrong dump cannot produce a wrong theorem. If the compiler, the runtime under the harness or any of
the Python scripts made a mistake, the test of some table would fail and the build would stop. For the
same reason the harness and the Python scripts are not part of what the final theorem rests on.

## 6. When to run it again

The dump depends only on the pill. When `pill/steel.pill` changes, run the command of section 4 to
`pill/skadump.jam`, then make new certificates with `check.py`, then run `linkgen/regen.sh` to write the
tables again (once for each of its two lists, see `tables.md` section 7). A dump that does not belong to the pill is caught by the build: the proofs apply the rows of
a table to the formulas of the pill's arms, and a row with another formula does not fit.
