#!/bin/bash
# usage: tools/run/regdumps.sh SET OUTDIR [seconds]   (from formalization/: the hint dump OUTDIR/hint.txt and the shape dump OUTDIR/shape.txt of the registered set SET, from the desk of this worktree; prints how each differs from the committed dump)
# The procedure of tools/hoon/sweepaudit.py: one run of the instrumented library per set gives both dumps.
# SET: regsmall soft order call mutual mutsoft zero finish sweep later never hot mean.
set -u
F=$(readlink -f "$(dirname "$(readlink -f "$0")")/../..")
HV=${HEAVY:-/home/kirill/work/ska-scratch/formalization-keep/tools/heavy.sh}
SET=$1; mkdir -p "$2"; OUT=$(readlink -f "$2"); SEC=${3:-1800}
cd "$F/tools/hoon"
extra=""; keep=""
case "$SET" in
  hot) extra="--hot";;
  mean) extra="--no-keys"; keep="--keep-cases m1,m2,m3,m4,m5,m6";;
esac
python3 sccreal.py "$OUT" --hint --one --reg "$SET" --shape-lib $extra > "$OUT/instr.log" 2>&1 || { echo "$SET: sccreal.py failed"; tail -3 "$OUT/instr.log"; exit 1; }
LIB="$OUT/lib.hoon"
# (the set `soft` was run with the prints of sixbranch.py, which the parsers skip: the dump is the same without them,
# and sixbranch.py fails its own assertion on the text of +soft-new after the keyed fix, so it is not run here)
python3 sweepaudit.py --prep "$OUT" >> "$OUT/instr.log" 2>&1 || { echo "$SET: --prep failed"; tail -3 "$OUT/instr.log"; exit 1; }
"$HV" 4G env RUNHOON_LIB="$LIB" ./runhoonreg.sh "$OUT/test.hoon" "$SEC" > "$OUT/out.txt" 2> "$OUT/run.err"
head -1 "$OUT/out.txt"
python3 sweepaudit.py --split "$OUT/out.txt" "$OUT" $keep >> "$OUT/instr.log" 2>&1 || { echo "$SET: --split failed"; tail -3 "$OUT/instr.log"; exit 1; }
h=reg${SET}hintdump.txt; [ "$SET" = regsmall ] && h=regscchintdump.txt
s=reg${SET}shapedump.txt
for p in "hint.txt $h" "shape.txt $s"; do
  set -- $p
  if [ -f "$2" ]; then
    echo "$SET $1: $(wc -l < "$OUT/$1") lines, committed $2 $(wc -l < "$2") lines, lines that differ: $(diff "$OUT/$1" "$2" | grep -c '^[<>]')"
  else
    echo "$SET $1: $(wc -l < "$OUT/$1") lines, no committed $2"
  fi
done
