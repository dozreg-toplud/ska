#!/bin/bash
# usage: tools/linkgen/regen.sh DUMP.jam CHECK.pickle [OUTDIR]      (run from formalization/, through heavy.sh 6G)
# Regenerates every table of tools/linkgen/tables.txt: layer one (gen.py) and layer two (l2gen.py), from a dump
# of the pill's analysis of itself (skadump.sh) and the certificates of check.py (--mode none --lean).
# The links are regenerated at every pill, never patched: an arm's Nock can change with no change of its Hoon.
set -euo pipefail
H=$(dirname "$(readlink -f "$0")")
D=$1; C=$2; O=${3:-}
[ -n "$O" ] || python3 "$H/l2gen.py" --mold-index
grep -v '^#' "${REGEN_TABLES:-$H/tables.txt}" | while IFS='|' read -r head one two; do
  set -- $head; name=$1; mode=$2
  [ -n "$name" ] || continue
  python3 "$H/gen.py" "$D" "$C" "$name" --$mode $one ${O:+--out "$O"} | grep '^rows'
  # a table with no arm in the third column is layer one only
  [ -n "$O" ] || [ -z "${two// /}" ] || python3 "$H/l2gen.py" "$name" $two
done
# (track PIL, run thirteen) LAYER TWO IN PARTS, for a table whose whole L2.lean does not fit one process (the trap of
# `+run`; helper k35's design, S/l2k/k35/HEAVY-AUDIT.md): a line `#PARTS NAME N | ARMS..` of the list file.  The row of
# NAME has the CALLEE entries in its third column: the loop above wrote them as Gen/NAME/L2.lean, which is cut into the
# chain L2p0, L2p1, .. (N entries a module: `l2parts.py NAME chain N`); then ARMS.. (the cases, the trap, the gate) are
# generated behind the callees and cut into one table each, Gen/NAMEc_TAG/L2.lean (`l2parts.py NAME cases`); the whole
# L2.lean is removed: nobody builds it, and a file nobody builds goes stale unseen.
[ -n "$O" ] || { grep '^#PARTS ' "${REGEN_TABLES:-$H/tables.txt}" || true; } | while IFS='|' read -r head cases; do
  set -- $head; name=$2; n=$3
  two=$(grep -v '^#' "${REGEN_TABLES:-$H/tables.txt}" | awk -F'|' -v n="$name" '{ split($1, a, " "); if (a[1] == n) print $3 }')
  [ -n "${two// /}" ] || { echo "regen.sh: #PARTS $name: no row with callee entries"; exit 1; }
  python3 -I "$H/l2parts.py" "$name" chain "$n" | tail -1
  python3 "$H/l2gen.py" "$name" $two $cases | tail -1
  python3 -I "$H/l2parts.py" "$name" cases | tail -2
  rm -f "lemmas/Link/Gen/$name/L2.lean"
done
