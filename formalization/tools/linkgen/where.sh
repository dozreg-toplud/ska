#!/bin/bash
# usage: tools/linkgen/where.sh LOG TABLE 'NAME-PART' [ROUNDS]     (from formalization/; TABLE as in Gen/, e.g. XSock)
# WHERE THE RUN OF A SCRIPT STOPS.  Writes lemmas/Link/Gen/TABLE/Dbg.lean by tools/linkgen/dbg.py (every other proof
# `sorry`; the loop of the theorem whose name holds NAME-PART, e.g. 'sure-at».l2', traced: `ALT k` for each
# alternative of the loop that fires, `ROUND` per round; the goals after ROUNDS rounds, default all, 0 = before the
# loop), builds it as the lake target lemmas.Link.Gen.TABLE.Dbg (tools/linkgen/build.sh: local, or REMOTE=1),
# prints the list of alternatives, how often each fired and the number of goals left, and DELETES Dbg.lean.
# The goals are in LOG after the last `ROUND`: read them with grep / cut -c1-300 (one goal can be 200 lines).
set -u
H=$(dirname "$(readlink -f "$0")")
[ $# -ge 3 ] || { echo "usage: where.sh LOG TABLE NAME-PART [ROUNDS]"; exit 2; }
LOG=$1; T=$2; shift 2
python3 "$H/dbg.py" "$T" "$@" | cut -c1-160
"$H/build.sh" "$LOG" "lemmas.Link.Gen.$T.Dbg" > /dev/null
rm -f "lemmas/Link/Gen/$T/Dbg.lean"
echo "fired: $(grep -o "ALT [0-9]*\|ROUND" "$LOG" | sort | uniq -c | tr '\n' ' ')"
echo "goals left: $(grep -c '^⊢\|^ *⊢' "$LOG")    errors: $(grep -c ': error' "$LOG")"
