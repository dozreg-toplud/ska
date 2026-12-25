#!/bin/bash
# capped.sh [-m SIZE | SIZE] CMD...: run CMD under a memory cap (default 8G, no swap),
# so that a runaway Lean check dies alone instead of taking the machine down.
MEM=8G
if [ "$1" = "-m" ]; then MEM=$2; shift 2
# With a bare SIZE it stands in for a launcher that keeps a budget over several jobs ($HEAVY): say so in the log.
elif [[ "$1" =~ ^[0-9]+[GM]$ ]]; then MEM=$1; shift; echo "capped.sh: cap $MEM, not a machine-wide budget" >&2; fi
exec systemd-run --user --scope -q -p MemoryMax=$MEM -p MemorySwapMax=0 -- "$@"
