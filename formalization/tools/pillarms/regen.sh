#!/bin/bash
# regen.sh [PILL]: every generated file of a pill, with the pill as the ONLY input (track T,
# README Gaps 32).  After a pill switch the whole procedure is: build the pill, run this, `lake
# build`; only theorems about arms whose Nock changed can fail.  Run from anywhere.
#
#   1. PILL (default pill/steel.pill) is copied to pill/steel.pill;
#   2. core/Pill.lean (the pill as an atom), lemmas/Pill/{Nouns,Arm,Facts.lean} and
#      lemmas/Pill/Cue (tools/pill2core.py, pill2lean.py, pill2cue.py);
#   3. the arm table, read from the TYPE that the pill's trap holds (runpill.sh runs armtab.hoon
#      in the pill's own hoon.hoon, about 2 s; no compile of the library), then the names of
#      every path in the pill (names.json), the axis check and lemmas/Pill/Arms.lean;
#   4. lemmas/Pill/Cuts.lean: the nouns that cuts.tsv declares inside arms (cuts.py);
#   5. every generator of tools/gen/MANIFEST.tsv (tools/gen/manifest.py): the generators locate
#      their arms by Hoon path through armtab.json and names.json, so they need no edit; the
#      run prints the files that changed (a file whose text is the same keeps its mtime).
# Every python that loads the pill runs through heavy.sh (memory cap, machine-wide slots).
set -e
H=$(dirname "$(readlink -f "$0")")
F=$(readlink -f "$H/../..")
HV=${HEAVY:-/home/kirill/work/ska-scratch/formalization-keep/tools/heavy.sh}
P=$(readlink -f "${1:-$F/pill/steel.pill}")
cd "$F"
[ "$P" = "$F/pill/steel.pill" ] || cp "$P" pill/steel.pill
sha256sum pill/steel.pill
$HV 4G python3 tools/pill2core.py pill/steel.pill core/Pill.lean
# the arm table first: pill2lean.py reads the axes of the arms of the door of +comp from it
python3 tools/pillarms/armtab.py table
$HV 4G python3 tools/pill2lean.py pill/steel.pill lemmas/Pill
$HV 4G python3 tools/pill2cue.py pill/steel.pill lemmas/Pill/Cue
$HV 4G python3 tools/pillarms/armtab.py names
python3 tools/pillarms/axischeck.py --cited tools/pillarms/cited.json > tools/pillarms/axischeck.txt
head -2 tools/pillarms/axischeck.txt
python3 tools/pillarms/armlean.py
$HV 4G python3 tools/pillarms/cuts.py
$HV 4G python3 tools/gen/manifest.py
