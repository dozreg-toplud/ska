#!/bin/bash
# usage: tools/linkgen/progress.sh DUMP.jam CHECK.pickle [OUT.tsv]     (from formalization/; it caps itself)
# THE TABLE of the generated links at this head, by one command: builds lemmas.Link.All (the log has the time
# and the axioms of every generated theorem), then tools/linkgen/progress.py.
set -u
H=$(dirname "$(readlink -f "$0")")
K=/home/kirill/work/ska-scratch/formalization-keep
HV="env HEAVY_SLOTS=24 HEAVY_CORES=0-13,16-29 HEAVY_THREADS=4 HEAVY_MINFREE_GB=10 $K/tools/heavy.sh"
LOG=$(mktemp)
$HV 8G timeout 3000 lake build lemmas.Link.All > "$LOG" 2>&1
$HV 6G python3 "$H/progress.py" "$1" "$2" "$LOG" ${3:+--tsv "$3"}
rm -f "$LOG"
