# `proofs/generated/`: the files that scripts write

No file under `generated/Link`, `generated/Pill` or `generated/ArmParts` is written or edited by hand. Each
is the output of a script in `generated/tools`, and Lean checks each like any other file of the proof, so
the scripts are not trusted: a wrong script gives a file that does not build, not a wrong theorem.

`generated/Pill` holds the pill as named Lean nouns and the proof that `cue` of the pill's number gives
them. `generated/Link` holds the link theorems of single arms, one directory for each table of arms.
`generated/ArmParts` holds three large arms cut into named parts.

The scripts, what each one does and how to run them again are described in
[`tools/README.md`](tools/README.md). The proof that uses the link theorems is described in
[`../Link/README.md`](../Link/README.md).
