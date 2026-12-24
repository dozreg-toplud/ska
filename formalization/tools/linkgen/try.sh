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
# DUMP and CHECK default to the dump of the pill b24b77c7 (eighth Hoon round) in track PIL's scratch.
set -eu
H=$(dirname "$(readlink -f "$0")")
K=/home/kirill/work/ska-scratch/formalization-keep
P=$K/scratch-2026-12-10/track-rn1/pil
D=${DUMP:-$P/dump/dump-b24b.jam}; C=${CHECK:-$P/dump/check-nonelean3-b24b.pickle}
[ $# -ge 2 ] || { echo "usage: try.sh NAME ARM..."; exit 2; }
name=X$1; shift
# (track PS, run three; found by track L2M) NO STALE TABLE: the old layer two of this scratch table goes first.  When
# a step below fails (a syntax error of a spec file, a failed check of layer one) nothing is left that build.sh or
# where.sh could take for the table of the entries as they are now
rm -f "$H/../../lemmas/Link/Gen/$name/L2.lean" "$H/../../lemmas/Link/Gen/$name/Dbg.lean"
two=${L2:-}; [ -n "$two" ] || for a in "$@"; do two="$two ${a%+}"; done
env HEAVY_SLOTS=${HEAVY_SLOTS:-16} "$K/tools/heavy.sh" 6G timeout 600 python3 "$H/gen.py" "$D" "$C" "$name" --alone "$@" > "/tmp/try-$name.$$" 2>&1 && e=0 || e=$?
grep '^rows [0-9]\|^grown' "/tmp/try-$name.$$" | cut -c1-600 || true
# a failure of LAYER ONE (the check of an arm, a callee without a certificate) is shown, not hidden (helper k1)
if [ $e -ne 0 ]; then echo "LAYER ONE FAILED (gen.py exit $e): no table is written.  Its last lines:"; tail -8 "/tmp/try-$name.$$" | cut -c1-300; rm -f "/tmp/try-$name.$$"; exit 1; fi
rm -f "/tmp/try-$name.$$"
python3 "$H/l2gen.py" "$name" $two || { e=$?; echo "LAYER TWO FAILED (l2gen.py exit $e): NO table is written (the old L2.lean of $name was removed: there is nothing to build or trace)"; exit 1; }
echo "build: tools/linkgen/build.sh LOG lemmas.Link.Gen.$name.L2"
