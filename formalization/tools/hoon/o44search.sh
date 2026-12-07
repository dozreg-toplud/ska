#!/bin/bash
# o44search.sh SEED N DEPTH TWIN OUT [CALLS] (track O44; CALLS y, track O48: calls [2 a [1 b]] too, 2026-12-07, TEST ONLY): one run of o44search.hoon
# (N random formulas of depth DEPTH, TWIN y for & or n for |) on the real compiler, under heavy.sh; the ~& prints
# go to OUT (runhoon.sh evaluates the test twice: o44search.py reads up to the first total).  Then
#   o44search.py --rb OUT > OUT.tsv           the rb straights: n-args, formula, bad count, blocks
#   o44search.py --lean OUT.tsv > X.lean      Lean data and the model's level / alias evals
set -u
D=$(dirname "$(readlink -f "$0")")
dots() { echo "$1" | rev | sed 's/\([0-9]\{3\}\)/\1./g; s/\.$//' | rev; }
tmp=$(mktemp -d)
if [ "$4" = y ]; then T='\&'; else T='|'; fi
if [ "${6:-n}" = y ]; then C='\&'; else C='|'; fi
sed -e "s/SEED/$(dots "$1")/" -e "s/NNN/$(dots "$2")/" -e "s/DEPTH/$3/" -e "s/TWIN/$T/" -e "s/CALLS/$C/" "$D/o44search.hoon" > "$tmp/t.hoon"
HEAVY_THREADS=2 /home/kirill/work/ska-scratch/formalization-keep/tools/heavy.sh 4G timeout 2400 \
  "$D/runhoon.sh" "$tmp/t.hoon" 2300 > "$tmp/out" 2>&1
cp "$tmp/out" "$5"
rm -rf "$tmp"
