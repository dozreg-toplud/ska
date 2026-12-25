#!/bin/bash
# regen.sh [PILL]: every generated file of a pill, with the pill as the ONLY input.
# After a pill switch the whole procedure is: build the pill, run this, `lake
# build`; only theorems about arms whose Nock changed can fail.  Run from anywhere.
#
#   1. PILL (default pill/steel.pill) is copied to pill/steel.pill;
#   2. core/Pill.lean (the pill as an atom), proofs/generated/Pill/{Nouns,Arm,Facts.lean} and
#      proofs/generated/Pill/Cue (proofs/generated/tools/pill2core.py, pill2lean.py, pill2cue.py);
#   3. the arm table, read from the TYPE that the pill's trap holds (runpill.sh runs armtab.hoon
#      in the pill's own hoon.hoon, about 2 s; no compile of the library), then the names of
#      every path in the pill (names.json), the axis check and proofs/generated/Pill/Arms.lean;
#   4. proofs/generated/Pill/Cuts.lean: the nouns that cuts.tsv declares inside arms (cuts.py);
#   5. every script of proofs/generated/tools/gen/MANIFEST.tsv (proofs/generated/tools/gen/manifest.py): the scripts locate
#      their arms by Hoon path through armtab.json and names.json, so they need no edit; the
#      run prints the files that changed (a file whose text is the same keeps its mtime).
# Every python that loads the pill runs under a memory cap: the launcher $HEAVY, default ../capped.sh.
set -e
H=$(dirname "$(readlink -f "$0")")
F=$(readlink -f "$H/../../../..")
HV=${HEAVY:-$H/../capped.sh}
P=$(readlink -f "${1:-$F/pill/steel.pill}")
cd "$F"
[ "$P" = "$F/pill/steel.pill" ] || cp "$P" pill/steel.pill
sha256sum pill/steel.pill
$HV 4G python3 proofs/generated/tools/pill2core.py pill/steel.pill core/Pill.lean
# the arm table first: pill2lean.py reads the axes of the arms of the door of +comp from it
python3 proofs/generated/tools/pillarms/armtab.py table
$HV 4G python3 proofs/generated/tools/pill2lean.py pill/steel.pill proofs/generated/Pill
$HV 4G python3 proofs/generated/tools/pill2cue.py pill/steel.pill proofs/generated/Pill/Cue
$HV 4G python3 proofs/generated/tools/pillarms/armtab.py names
python3 proofs/generated/tools/pillarms/axischeck.py --cited proofs/generated/tools/pillarms/cited.json > proofs/generated/tools/pillarms/axischeck.txt
head -2 proofs/generated/tools/pillarms/axischeck.txt
python3 proofs/generated/tools/pillarms/armlean.py
$HV 4G python3 proofs/generated/tools/pillarms/cuts.py
$HV 4G python3 proofs/generated/tools/gen/manifest.py
