# The tools: the scripts that write the Lean files of `proofs/generated`

Nothing in `proofs/generated/Pill`, `proofs/generated/Link` and `proofs/generated/ArmParts` is written by
hand. Each file there is the output of a script in this directory, and running the script again on the
same pill writes the same text. Lean checks every generated file like any other file, so no script here
is trusted by the proof. A wrong script gives a file that does not build, not a wrong theorem.

There is one output that Lean cannot check, because it is part of the statement: `core/Pill.lean`, the
pill as a number. A reader compares it with the file by `python3 pill2core.py --check pill/steel.pill
core/Pill.lean`, and `pill.md` section 2 says what that command does.

## 1. What is here, and where it is described

| directory or file | what it does | document |
|---|---|---|
| `pill2core.py`, `pill2lean.py`, `pill2cue.py`, `nouns.py` | turn `pill/steel.pill` into `core/Pill.lean` (the number), `proofs/generated/Pill` (the nouns with names) and the proof that the two agree | [`pill.md`](pill.md) |
| `pillarms/` | finds the arms of the compiler inside the pill by their Hoon path, for example `s6/meet-sure`, and writes `proofs/generated/Pill/Arms.lean` | [`pillarms/pillarms.md`](pillarms/pillarms.md) |
| `gen/` | cuts three large arms into named parts, the files of `proofs/generated/ArmParts` | [`gen/armparts.md`](gen/armparts.md) |
| `linkgen/skadump.sh` | runs the compiler on its own code and saves its analysis as a file, the dump | [`linkgen/skadump.md`](linkgen/skadump.md) |
| `linkgen/check.py` | finds for every bell of the dump a certificate that Lean then checks | [`linkgen/check.md`](linkgen/check.md) |
| `linkgen/firstfact.py`, `secondfact.py`, `regen.sh`, `regen-secondfact.sh` | the link scripts: they write the link tables of `proofs/generated/Link` from the dump, the certificates and the data files `linkgen/*.txt` | [`linkgen/tables.md`](linkgen/tables.md) |
| `capped.sh` | runs a command under a memory cap | section 3 below |

The proof that uses the link tables is described in `proofs/Link/README.md`.

## 2. Running them again

1. After a change of `pill/steel.pill`: `pillarms/regen.sh` runs the pill scripts, `pillarms/` and `gen/`
   in the right order.
2. After a change of the pill the link tables need a new dump: `linkgen/skadump.sh` writes it,
   `linkgen/check.py` finds the certificates, and `linkgen/regen.sh` writes the tables. It runs twice,
   once for the list `linkgen/tables.txt` and once for `linkgen/tables-heavy.txt`. After a change of
   `linkgen/firstfact.py` alone it runs again on the same dump.
3. After a change of a spec entry, of a mold entry or of `linkgen/secondfact.py`, the command
   `linkgen/regen-secondfact.sh ALL` writes the second fact of every arm again. It needs no dump. The words
   spec entry, mold entry and second fact are explained in `linkgen/tables.md`, which also has the
   commands in full.
4. The scripts that start Hoon (`linkgen/skadump.sh`, `pillarms/runpill.sh`, `pillarms/steelgen.sh`) need
   the harness binary `nct` and read its path from the environment variable `SKA_NCT`. The document
   [`harness.md`](harness.md) says what it is and how to build it. Building the Lean tree does not need it.

## 3. Memory

Some of these jobs load the whole pill or a whole table, so they run under a memory cap. The scripts that
drive other scripts (`pillarms/regen.sh`, `pillarms/steelgen.sh`, `gen/manifest.py --each`,
`linkgen/build.sh`, `linkgen/trial-table.sh`) cap each heavy step themselves. They read the launcher from the
environment variable `HEAVY` and call it as `$HEAVY SIZE COMMAND`. A line of `pillarms/regen.sh`, for
example, is `$HV 4G python3 proofs/generated/tools/pill2lean.py pill/steel.pill proofs/generated/Pill`,
where `HV` is that launcher. Without the variable the launcher is `capped.sh` of this directory, which
caps that one job and prints the line `capped.sh: cap 4G, not a machine-wide budget`. A machine that runs
several such jobs at once should set `HEAVY` to a launcher that also keeps a budget on their sum.

A script that is one job, such as `linkgen/check.py` or `linkgen/regen.sh`, does not cap itself. The
first lines of each say under which cap to start it, for example `capped.sh 6G python3
proofs/generated/tools/linkgen/check.py DUMP.jam`.
