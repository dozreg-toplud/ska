#!/bin/bash
# usage: tools/run/testcopy.sh CLOSURE.tsv SKIP.tsv OPTS.txt LOG MODULE...   (from formalization/: writes under checks/RunT the COPIES of the declarations of CLOSURE.tsv that are not in SKIP.tsv, for a test of the models on a tree whose old files do not build; builds the MODULEs; an `unknown namespace` error adds a --drop-open to OPTS.txt and repeats.  checks/RunT is not committed: one definition of each model stays in the tree)
set -u
C=$1; SK=$2; OPTS=$3; LOG=$4; shift 4
touch "$OPTS"
for round in 1 2 3 4 5 6 7 8 9 10; do
  find checks/RunT -name '*.lean' -not -path 'checks/RunT/Test/*' -delete 2>/dev/null
  python3 tools/run/split.py "$C" 244d3dcb --opts-file "$OPTS" --copy . checks.RunT "$SK" > "$LOG.split" 2>&1 || { tail -5 "$LOG.split"; exit 1; }
  HEAVY_THREADS=8 /home/kirill/work/ska-scratch/formalization-keep/tools/heavy.sh 14G lake build "$@" > "$LOG" 2>&1
  new=$(grep -o "checks/RunT/[A-Za-z/0-9]*\.lean:[0-9]*:[0-9]*: unknown namespace \`[A-Za-z.0-9]*\`" "$LOG" | grep -v "RunT/Test/" | sed -E 's|checks/RunT/Checks/([A-Za-z/0-9]*)\.lean:.*`(.*)`|checks.\1:\2|; s|checks/RunT/([A-Za-z/0-9]*)\.lean:.*`(.*)`|lemmas.\1:\2|; s|/|.|g' | sort -u)
  [ -z "$new" ] && break
  for x in $new; do printf -- '--drop-open\n%s\n' "$x" >> "$OPTS"; done
done
echo "rounds: $round"; tail -1 "$LOG.split"; tail -1 "$LOG"; grep -m12 'error' "$LOG" | cut -c1-260
