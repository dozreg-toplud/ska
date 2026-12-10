#!/bin/bash
# usage: tools/run/resplit.sh CLOSURE.tsv LOG [split.py options]   (from formalization/, on a tree whose lemmas/ and checks/ have no uncommitted hand edit: undoes the last split, splits again, builds lemmas/Run/Model, prints the failures)
set -u
C=$1; LOG=$2; shift 2
git checkout -q -- lemmas checks && rm -rf lemmas/Run/Model
python3 tools/run/split.py "$C" 244d3dcb "$@" --apply > "$LOG.split" 2>&1 || { tail -5 "$LOG.split"; exit 1; }
grep 'NOTE\|PRIVATE\|SYNTAX' "$LOG.split"; tail -1 "$LOG.split"
mods=$(find lemmas/Run/Model -name '*.lean' | sed 's/\.lean$//; s/\//./g' | tr '\n' ' ')
HEAVY_THREADS=8 /home/kirill/work/ska-scratch/formalization-keep/tools/heavy.sh 12G lake build $mods > "$LOG" 2>&1
echo "built: $(grep -c '^✔' "$LOG"), failed: $(grep -c '^✖' "$LOG")"
grep '^✖' "$LOG" | cut -c1-100 | head -20
grep -m10 'error:' "$LOG" | cut -c1-300
