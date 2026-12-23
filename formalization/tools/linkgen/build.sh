#!/bin/bash
# usage: tools/linkgen/build.sh LOG TARGET...        (from formalization/; it caps itself and kills its process group)
# `lake build TARGET...` with the log in LOG, then the lines that matter: the errors (first 30), the time of each
# generated theorem (`L2TIME`), the axioms of each `.l2`, `exit N` and `sorry N` (both appended to LOG).
#   local (default)   under K/tools/heavy.sh 8G, BUILD_TIMEOUT seconds (default 580)
#   REMOTE=1          on the second machine by K/tools/remote-lake.sh (copies this worktree's formalization/ there)
# A CLOSING ARM: exit 0, sorry 0, a line `L2TIME ARM n ms`, and `«ARM».l2' depends on axioms: [propext,
# Classical.choice, Quot.sound]`.  A failing one says `unsolved goals`: the goals in the log are the state AFTER
# the last step of the script, not where the run stopped (for that: tools/linkgen/where.sh).
set -u
K=/home/kirill/work/ska-scratch/formalization-keep
[ $# -ge 2 ] || { echo "usage: build.sh LOG TARGET..."; exit 2; }
LOG=$1; shift
if [ -n "${REMOTE:-}" ]; then
  "$K/tools/remote-lake.sh" "$(readlink -f ..)" "$@" > "$LOG" 2>&1; e=$?
else
  HEAVY_SLOTS=${HEAVY_SLOTS:-16} HEAVY_THREADS=${HEAVY_THREADS:-4} setsid -w "$K/tools/heavy.sh" 8G timeout -k 5 "${BUILD_TIMEOUT:-580}" lake build "$@" > "$LOG" 2>&1; e=$?
fi
echo "exit $e" >> "$LOG"
echo "sorry $(grep -c "declaration uses .sorry.\|sorryAx" "$LOG")" >> "$LOG"
grep -E "^error|: error" "$LOG" | head -30 | cut -c1-300
grep "L2TIME" "$LOG" | cut -c1-200
grep "\.l2' depends on axioms" "$LOG" | sed 's/^.*Formalization.Link.Gen.//' | cut -c1-200
tail -2 "$LOG"
