#!/bin/bash
# usage: proofs/generated/tools/linkgen/regen.sh DUMP.jam CHECK.pickle [OUTDIR]      (run from formalization/, under a memory cap, for example `proofs/generated/tools/capped.sh 6G`)
# Regenerates every table of proofs/generated/tools/linkgen/tables.txt (or of the file that REGEN_TABLES names, e.g.
# proofs/generated/tools/linkgen/tables-heavy.txt; with REGEN_ONLY="NAME.." only the tables named): the first fact (firstfact.py) and the second fact
# (secondfact.py, one module per arm; the second fact alone, which needs no dump, is regen-secondfact.sh), from a dump
# of the pill's analysis of itself (skadump.sh) and the certificates of check.py (--mode none --lean).
# The links are regenerated at every pill, never patched: an arm's Nock can change with no change of its Hoon.
set -euo pipefail
H=$(dirname "$(readlink -f "$0")")
D=$1; C=$2; O=${3:-}
grep -v '^#' "${REGEN_TABLES:-$H/tables.txt}" | while IFS='|' read -r head one two more; do
  set -- $head; name=$1; mode=$2
  [ -n "$name" ] || continue
  # REGEN_ONLY="Comp B18": only these tables
  [ -z "${REGEN_ONLY:-}" ] || [[ " $REGEN_ONLY " == *" $name "* ]] || continue
  python3 "$H/firstfact.py" "$D" "$C" "$name" --$mode $one ${O:+--out "$O"} | grep '^rows'
  # a table with no arm in the third column is first facts only
  # every further column is a further import group of the second fact (`//` to secondfact.py, which explains it at ARM_NEEDS)
  [ -n "$O" ] || [ -z "${two// /}" ] || python3 "$H/secondfact.py" "$name" $two ${more:+// ${more//|/ // }}
done
