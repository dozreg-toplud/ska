#!/bin/bash
# usage: tools/linkgen/try.sh NAME ARM...        (from formalization/; it caps itself; no lake)
# A SCRATCH TABLE for the test of one mold or one script: lemmas/Link/Gen/XNAME (the `X` is put in front; the
# directories `Gen/X*` are in .gitignore and never committed).  Layer one of the arms as given (`ARM+` = with the
# bells of no arm name that it calls), layer two of the same arms in the order given (a callee before its
# caller; L2='ARM ..' in the environment gives another list for layer two).  Then build it:
#     tools/linkgen/build.sh LOG lemmas.Link.Gen.XNAME.L2              (REMOTE=1 in front: on the second machine)
# and, where it does not close:   tools/linkgen/where.sh LOG XNAME 'ARM-PART».l2' [ROUNDS]
# ACCEPTED when the build exits 0 and the log has, for each arm, the line
#     'Formalization.Link.Gen.XNAME.«ARM».l2' depends on axioms: [propext, Classical.choice, Quot.sound]
# (no `sorryAx`), and the theorem has no hypothesis that tools/linkgen/spec*.txt does not name.
# (The scripts try.sh / build.sh / where.sh / dbg.py are ONE kit with track L2M's S/l2m/kit: gen.sh, hv.sh, hl.sh,
# dbg2.py were taken into the tree under these names, 2026-12-23.)
# DUMP and CHECK default to the dump of the pill 2a47c536 in track PIL's scratch.
set -eu
H=$(dirname "$(readlink -f "$0")")
K=/home/kirill/work/ska-scratch/formalization-keep
P=$K/scratch-2026-12-10/track-rn1/pil
D=${DUMP:-$P/dump/dump-2a47.jam}; C=${CHECK:-$P/dump/check-nonelean3-2a47.pickle}
[ $# -ge 2 ] || { echo "usage: try.sh NAME ARM..."; exit 2; }
name=X$1; shift
two=${L2:-}; [ -n "$two" ] || for a in "$@"; do two="$two ${a%+}"; done
env HEAVY_SLOTS=${HEAVY_SLOTS:-16} "$K/tools/heavy.sh" 6G timeout 600 python3 "$H/gen.py" "$D" "$C" "$name" --alone "$@" | grep '^rows'
python3 "$H/l2gen.py" "$name" $two
echo "build: tools/linkgen/build.sh LOG lemmas.Link.Gen.$name.L2"
