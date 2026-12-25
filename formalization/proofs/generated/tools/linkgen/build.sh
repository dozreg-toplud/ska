#!/bin/bash
# usage: proofs/generated/tools/linkgen/build.sh LOG TARGET...        (from formalization/; it caps itself and kills its process group)
# `lake build TARGET...` with the log in LOG, then the lines that matter: the errors (first 30), the time of each
# generated theorem (`LINKTIME`), the axioms of each `.link`, `exit N` and `sorry N` (both appended to LOG).
#   local (default)   under the capped launcher ($HEAVY, default ../capped.sh) with 8G, BUILD_TIMEOUT seconds (default 580)
#   REMOTE=1          on a second machine by the script $REMOTE_LAKE (called with this formalization/ and the targets)
# A CLOSING ARM: exit 0, sorry 0, a line `LINKTIME ARM n ms`, and `«ARM».link' depends on axioms: [propext,
# Classical.choice, Quot.sound]`.  A failing one says `unsolved goals`: the goals in the log are the state AFTER
# the last step of the script, not where the run stopped (for that: proofs/generated/tools/linkgen/where-stops.sh).
set -u
HV=${HEAVY:-$(dirname "$(readlink -f "$0")")/../capped.sh}
[ $# -ge 2 ] || { echo "usage: build.sh LOG TARGET..."; exit 2; }
LOG=$1; shift
if [ -n "${REMOTE:-}" ]; then
  "${REMOTE_LAKE:?build.sh: REMOTE=1 needs REMOTE_LAKE, the script that builds on the second machine}" "$(readlink -f ..)" "$@" > "$LOG" 2>&1; e=$?
else
  HEAVY_SLOTS=${HEAVY_SLOTS:-16} HEAVY_THREADS=${HEAVY_THREADS:-4} setsid -w "$HV" 8G timeout -k 5 "${BUILD_TIMEOUT:-580}" lake build "$@" > "$LOG" 2>&1; e=$?
fi
echo "exit $e" >> "$LOG"
echo "sorry $(grep -c "declaration uses .sorry.\|sorryAx" "$LOG")" >> "$LOG"
grep -E "^error|: error" "$LOG" | head -30 | cut -c1-300
grep "LINKTIME" "$LOG" | cut -c1-200
grep "\.link' depends on axioms" "$LOG" | sed 's/^.*Formalization.Link.Gen.//' | cut -c1-200
tail -2 "$LOG"
