# The generated link tables: what they prove, their files, and the scripts that write them

This document explains the words that the files under `proofs/generated/Link/` use (table, row, first fact,
second fact, spec entry, mold entry), then the files of one table, then the scripts that write them and
the data files those scripts read. The scripts are called the link scripts. The example throughout is the
arm `+meet-sure` of the compiler:

    ++  meet-sure
      |=  [a=need-ordered b=need-ordered]
      ^-  need-ordered
      ...

## 1. What is proved about one arm

For each arm of the compiler that the proof needs, two facts are proved, one on top of the other.

1. The first fact is about Nock only. It says that `+mink` on the arm's formula returns what the arm's
   `nomm` returns, on every subject that fits the sock of the arm's bell. The `nomm` comes from the dump,
   which is the saved result of the compiler analysing its own code (`pill/skadump.jam`, see
   [`skadump.md`](skadump.md)). The fact is proved by the checker, a Lean function that tests one bell of
   the dump (see [`check.md`](check.md)). For `+meet-sure` the first fact is the theorem
   `«s6/meet-sure/$».runs_nomm` of `proofs/generated/Link/MeetSure/FirstFact.lean`.
2. The second fact connects Nock to Lean. The model function is a Lean function written by hand after the
   Hoon of the arm, for example `meetSure : NeedOrd → NeedOrd → NeedOrd`. The fact says that the Nock of the
   arm, on the nouns of typed arguments, returns the noun of the model function's value. For `+meet-sure` it is this theorem of
   `proofs/generated/Link/MeetSure/SecondFact/s6_meet_sure.lean`:

       theorem «s6/meet-sure».link (lib : Lib) {ctx : Noun} (hctx : fits store meet_sure_context ctx)
           (a : NeedOrd) (b : NeedOrd) :
           ∀ (gul : Noun) (tr : Trace),
             minkR lib gul tr (C formula0 (C (C a.toNoun b.toNoun) ctx)) formula0
               = some (Tone.zero (meetSure a b).toNoun)

   It reads: take the gate whose battery is the formula `formula0` of `+meet-sure`, whose sample is the pair of
   the nouns of `a` and `b`, and whose context `ctx` fits what the arm's bell knows of it. The Lean text
   for "the noun `y` fits the knowledge `k`" is `fits store k y`. Then `+mink` on that gate returns the noun
   of `meetSure a b`. A statement of this shape is called a link.

The second fact is proved by running the `nomm` of the first fact step by step beside the model function.
Both proofs are written by the link scripts, not by hand.

## 2. A table and a row

A table is a set of bells that are checked and proved together, written out as one directory of Lean files
under `proofs/generated/Link/`. For example the table `MeetSure` holds the bells of `+meet-sure` and `+lax-out`
and of what they call. A row is one bell in a table: its sock, its formula, its certificate, and its claim
about its product. The certificate is the tree of rule names that says how each node of the formula became
its node of the `nomm`, and `check.py` finds it. The names of the arms, such as `s6/meet-sure/$`, are the
paths under which the scripts of `pillarms/` find the arm's formula in the pill.

Bells are grouped into tables for two reasons. A call from one row to another is checked inside the table,
so a table must hold the callees of its rows. And Lean checks a table as one piece of data, so a table that
is too large costs too much memory, which is why there are 33 of them.

## 3. The files of one table

The table `MeetSure` is the directory `proofs/generated/Link/MeetSure/` with these files. Every file begins with a
comment that says what it holds and which script wrote it.

| file | what it holds | written by |
|---|---|---|
| `Store.lean` | the noun store: the nouns that the rows name, as numbered definitions, so that the checker compares numbers and not nouns | `firstfact.py` |
| `Table.lean` | the rows, and the table `table` of all rows | `firstfact.py` |
| `Checked.lean` | the checks: Lean's kernel runs the checker on the table and on the rows of the listed arms (`row0_checked` for row 0) | `firstfact.py` |
| `FirstFact.lean` | the first fact of each listed arm, for example `«s6/meet-sure/$».runs_nomm` | `firstfact.py` |
| `SecondFact/s6_meet_sure.lean` | the second fact, one file per arm, so that an edit of one arm rebuilds one file. This table proves the second fact of `+meet-sure` only; that of `+lax-out` is in the table `Inter` | `secondfact.py` |
| `SecondFact/Common.lean` | what the files of the arms share: the imports, the options, and one equation per formula | `secondfact.py` |
| `SecondFact.lean` | imports every file of `SecondFact/`. A hand-written file that uses a link of the table imports this file | `secondfact.py` |

The name of a file in `SecondFact/` is the name of the arm with every run of other characters replaced by `_`,
so the arm `s6/meet-sure/$` gives `s6_meet_sure.lean`.

A large table has the same parts split further, so that lake builds them at the same time. There are three
such splits, and the table `RunTrap` of the trap of `+run` (601 rows) has all three.

1. The rows are in `Table0.lean` to `Table7.lean`, and `Tree.lean` puts them together as the table `table`. The
   check of each row is a file of its own, `Rows0.lean` to `Rows600.lean`, and `Checked.lean` collects them.
   A line of `tables.txt` asks for this split with `--shards 8 1000` among its arms, where 8 is the largest
   number of `Table` files and 1000 is the largest number of `Rows` files. The table `SwitchChains` has it too.
2. The first facts are in `FirstFact/P0.lean` to `FirstFact/P28.lean`, eight bells in each, over the shared
   definitions of `FirstFact/Defs.lean`. `FirstFact.lean` imports them all. `firstfact.py` makes this split by itself
   for a table with more than 40 listed bells, for example `CoerceLazy`.
3. The files of `SecondFact/` are in import groups. A second file of shared lines, `SecondFact/Common1.lean`, imports what
   only the later arms need, so that the earlier arms do not wait for it. In `RunTrap` the 132 callees of
   the trap are the first group, and the 82 files of the cases of the trap are the second. Section 6 says
   how a line of `tables-heavy.txt` asks for a second group.

## 4. A spec entry

The second fact needs information that is not in the dump: which Lean function is the model function, and
which lemmas the proof may use. `secondfact.py` derives most of it from the Hoon text of the arm and from the
Lean text of the model function. For example it reads the header `|=  [a=need-ordered b=need-ordered]` and
the name `meet-sure`, and concludes that the model function is `meetSure` with two arguments of the Lean
type of `need-ordered`. What it cannot derive is written by hand in the files `spec.txt` and `spec-*.txt`,
one entry per arm. Such an entry is called a spec entry. The one of `+meet-sure` is

    's6/meet-sure/$': dict(extra=['meetEnd']),

in `spec.txt`, and it says only that the proof may unfold the function `meetEnd`, which the model function
calls. The file `spec-34.txt` has an entry for the same arm with `extra=['consOrd']`. Entries for one arm
are merged, so the generated proof unfolds both. An arm with nothing to add needs no entry.

The merge has one rule that matters when an entry is edited. `secondfact.py` reads `spec.txt` first and then the
files `spec-*.txt` in the order of their names. For the keys that are lists (`extra`, `hyps`, `pre`,
`inline`, `assume`, `imports`) a later entry adds its items to the earlier ones. For every other key a
later entry replaces the earlier value. The head of `spec.txt` explains every key. The command

    python3 proofs/generated/tools/linkgen/secondfact.py --spec 's6/meet-sure/$'

prints the merged entry of an arm and the files it came from, here
`{'extra': ['meetEnd', 'consOrd'], '_files': ['spec.txt', 'spec-34.txt']}`.

## 5. A mold entry

The statement of the second fact speaks of typed values and of their nouns, so for every mold that occurs
in a gate header the script must know the Lean type and the function that turns a value into a noun. That
is a mold entry, in the files `molds.txt` and `molds-*.txt`. The one of `need-ordered` begins

    'need-ordered': dict(type='NeedOrd', enc='{}.toNoun', simp=['NeedOrd.toNoun', 'Tag.none', ...

It says that a `need-ordered` is a `NeedOrd` in Lean, that its noun is `x.toNoun`, and which lemmas open
that encoder in a proof. The Lean types and encoders themselves are written by hand in
`proofs/Link/Molds/`. The mold files are merged like the spec files, with the list keys `simp` and
`imports`. The command `python3 proofs/generated/tools/linkgen/secondfact.py --mold need-ordered` prints what
the script makes of a mold.

## 6. The data files that the link scripts read

All of them are in this directory, and each begins with a comment that gives its format.

| file | what it lists | read by |
|---|---|---|
| `tables.txt` | the tables, one per line: name, mode, the arms of the first fact, the arms of the second fact | `regen.sh`, `regen-secondfact.sh` |
| `tables-heavy.txt` | the one large table `RunTrap`, in the same format | `regen.sh` when `REGEN_TABLES` names it, `regen-secondfact.sh` |
| `spec.txt`, `spec-*.txt` | the spec entries (section 4) | `secondfact.py` |
| `molds.txt`, `molds-*.txt` | the mold entries (section 5) | `secondfact.py` |
| `registry-lib.txt`, `registry-pil.txt` | the hand-written links of library arms such as `+flop`, with the way a caller uses each | `secondfact.py` |
| `model-files.txt` | the Lean files in which `secondfact.py` looks for the definition of a model function, in the order of precedence | `secondfact.py` |
| `once.txt` | per table, the functions that Lean makes of a `match` expression (for example `Formalization.Link.chaseN.match_1`) and whose equations the file `SecondFact/Common.lean` must make once. The head of the file says when a line is needed | `secondfact.py` |

A line of `tables.txt` is

    MeetSure alone | s6/meet-sure/$ s6/lax-out/$ | s6/meet-sure/$

The mode `alone` is the only one in use. It means that the rows of the listed arms are checked, and that
the bells they call are rows of the table without a check of their own. An arm written `ARM+` in the
second column also brings in the bells without an arm name that it calls. The third column lists the arms
whose second fact is proved, a callee before its caller. A line with an empty third column is a table of
first facts only. A fourth column, which only `RunTrap` has, is a second import group of the second fact
(section 3, item 3).

Three scripts write parts of spec files. `spec-call-mono-next.py`, `spec-call-mono.py` and `spec-call-nary.py` each write the entries of one
family of cases of the trap of `+run`, because those entries differ only in a few words. For example
`spec-call-mono-next.py` writes the four entries of the direct call of `%2` at `mono` `&` with the goal `%next` into
`spec-02.txt`, between a `BEGIN` line and an `END` line that name the command. Such a block is changed
by changing the writer and running it again, not by hand.

## 7. Running the scripts

All commands run from `formalization/`. The scripts that load the dump need a memory cap (the README of
`proofs/generated/tools`, section 3).

1. Everything, after a change of the pill or of `firstfact.py`. The dump `DUMP.jam` and the certificates
   `CHECK.pickle` are the inputs (`skadump.md`, `check.md`):

       proofs/generated/tools/capped.sh 6G proofs/generated/tools/linkgen/regen.sh DUMP.jam CHECK.pickle
       REGEN_TABLES=proofs/generated/tools/linkgen/tables-heavy.txt \
         proofs/generated/tools/capped.sh 6G proofs/generated/tools/linkgen/regen.sh DUMP.jam CHECK.pickle

   The first command writes the 32 tables of `tables.txt`, the second the table `RunTrap`. With
   `REGEN_ONLY="MeetSure Comp"` in the environment only the named tables are written.
2. The second fact alone, after an edit of a spec entry, of a mold entry or of `secondfact.py`. It needs no
   dump, because `secondfact.py` reads the first facts from the `FirstFact.lean` that is already there:

       proofs/generated/tools/linkgen/regen-secondfact.sh MeetSure
       lake build proofs.generated.Link.MeetSure.SecondFact

   `regen-secondfact.sh ALL` does it for every table of both lists. A file is rewritten only when its text
   changes, so lake rebuilds only the arms whose text changed and the arms that import them.
3. One arm on trial, before its table is changed. `trial-table.sh NAME ARM...` writes a table `XNAME` that is
   not committed, `build.sh LOG TARGET...` builds it and prints the errors, and `where-stops.sh` with `trace-file.py`
   shows where a proof that does not close stops. The first lines of each script give its usage.

`firstfact.py` and `secondfact.py` can also be run on one table by hand. Their first lines give the arguments, and
`regen.sh` shows the call for each line of `tables.txt`.

## 8. What is trusted

Nothing in these inputs is trusted. A wrong spec entry or mold entry gives a theorem that Lean does not
accept, or a theorem about another function than the one the rest of the proof uses, and then the proofs
that use it do not build. The statement that a reader has to check by eye is only the final one in
`core/Statement.lean`.
