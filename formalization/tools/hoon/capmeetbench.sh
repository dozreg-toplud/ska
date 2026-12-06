#!/bin/bash
# capmeetbench.sh (track X18, 2026-12-06) KIND REPS PILL OUT.log: inline/bench.sh's run (same env, same harness nocw/nct) of
# one bench kind on PILL, from a cwd of our own (the harness may write dumps into its cwd).
# Run it under heavy.sh.
S=/home/kirill/work/ska-scratch; X=$S/x
K=$1; NR=$2; P=$(readlink -f "$3"); O=$(readlink -f "$4"); ulimit -c 0
case $K in
  ream) E="U3NC_PROBE=@$X/p-ream.hoon U3NC_PROBE_FILE=$X/hoon.hoon U3NC_REPS=$NR";;
  nuck) E="U3NC_PROBE=@$X/p-nuck2.hoon U3NC_PROBE_FILE=$X/nuck-in.txt U3NC_REPS=$NR";;
  mint) E="U3NC_MINT=$X/hoon.hoon U3NC_MINT_REAM=1 U3NC_MINT_SUT=noun U3NC_MINT_REPS=$NR";;
esac
C=$(dirname "$O")/cwd-$K; mkdir -p "$C"; cd "$C"
env $E U3NC_LOOM=32 U3NC_ONLY=nc U3NC_STEEL=$P timeout -s KILL 1500 $S/nocw/nct 2>&1 | tr '\r' '\n' | grep -v '^$' > "$O"
echo "exit ${PIPESTATUS[0]}"
