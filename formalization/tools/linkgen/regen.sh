#!/bin/bash
# usage: tools/linkgen/regen.sh DUMP.jam CHECK.pickle [OUTDIR]      (run from formalization/, through heavy.sh 6G)
# Regenerates every table of tools/linkgen/tables.txt: layer one (gen.py) and layer two (l2gen.py), from a dump
# of the pill's analysis of itself (skadump.sh) and the certificates of check.py (--mode none --lean).
# The links are regenerated at every pill, never patched: an arm's Nock can change with no change of its Hoon.
set -euo pipefail
H=$(dirname "$(readlink -f "$0")")
D=$1; C=$2; O=${3:-}
[ -n "$O" ] || python3 "$H/l2gen.py" --mold-index
grep -v '^#' "$H/tables.txt" | while IFS='|' read -r head one two; do
  set -- $head; name=$1; mode=$2
  [ -n "$name" ] || continue
  python3 "$H/gen.py" "$D" "$C" "$name" --$mode $one ${O:+--out "$O"} | grep '^rows'
  # a table with no arm in the third column is layer one only
  [ -n "$O" ] || [ -z "${two// /}" ] || python3 "$H/l2gen.py" "$name" $two
done
