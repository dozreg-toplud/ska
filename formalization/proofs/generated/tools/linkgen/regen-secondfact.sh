#!/bin/bash
# usage: proofs/generated/tools/linkgen/regen-secondfact.sh TABLE..        (run from formalization/; `ALL` for every table)
#
# Regenerates THE SECOND FACT of the named tables, and nothing else.  This is the loop after an edit of an arm's entry in a
# spec or mold file (proofs/generated/tools/linkgen/spec*.txt, molds*.txt), or of secondfact.py itself:
#
#     proofs/generated/tools/linkgen/regen-secondfact.sh Comp
#     lake build proofs.generated.Link.Comp.SecondFact
#
# The second fact is the proof, per arm, that the Nock of the arm computes what its Lean model computes.  secondfact.py writes
# it from the table's first fact (proofs/generated/Link/TABLE/FirstFact.lean, already on disk), the arm's entry in the spec files and the
# gate headers of the Hoon, so it needs no dump of the pill.  (After a change of the COMPILER the pill changes and
# the first fact changes with it: then run regen.sh, which needs the dump.)
#
# What is written, under proofs/generated/Link: TABLE/SecondFact/Common.lean, one module TABLE/SecondFact/ARM.lean per arm, and TABLE/SecondFact.lean, which
# imports them all.  A file is rewritten only when its text changes, so lake rebuilds only the arms whose proof text
# changed and the arms that import them.  Modules of arms that left the table are deleted.
#
# The tables and their arms are the rows of tables.txt and tables-heavy.txt: `NAME MODE | arms of the first fact | arms
# of the second fact`.
set -euo pipefail
H=$(dirname "$(readlink -f "$0")")
[ $# -gt 0 ] || { sed -n '2,4p' "$0"; exit 2; }
for t in "$@"; do
  found=
  while IFS='|' read -r head one two more; do
    set -- $head; name=${1:-}
    [ -n "$name" ] || continue
    [ "$t" = ALL ] || [ "$t" = "$name" ] || continue
    found=1
    [ -n "${two// /}" ] || { echo "$name: no arm with a second fact, nothing to do"; continue; }
    python3 "$H/secondfact.py" "$name" $two ${more:+// ${more//|/ // }} | tail -1
  done < <(grep -hv '^#' "$H/tables.txt" "$H/tables-heavy.txt")
  [ -n "$found" ] || { echo "regen-secondfact.sh: no table $t in tables.txt or tables-heavy.txt"; exit 1; }
done
