#!/bin/bash
# usage: proofs/generated/tools/linkgen/trial-table.sh NAME ARM...        (from formalization/; it caps itself; no lake)
# A SCRATCH TABLE for the test of one mold or one script: proofs/generated/Link/XNAME (the `X` is put in front; the
# directories `proofs/generated/Link/X*` are in .gitignore and never committed).  The first fact of the arms as given (`ARM+` = with the
# bells of no arm name that it calls), the second fact of the same arms in the order given (a callee before its
# caller; SECONDFACT_ARMS='ARM ..' in the environment gives another list for the second fact).  Then build it:
#     proofs/generated/tools/linkgen/build.sh LOG proofs.generated.Link.XNAME.SecondFact              (REMOTE=1 in front: on the second machine)
# and, where it does not close:   proofs/generated/tools/linkgen/where-stops.sh LOG XNAME 'ARM-PART».link' [ROUNDS]
# ACCEPTED when the build exits 0 and the log has, for each arm, the line
#     'Formalization.Link.Gen.XNAME.«ARM».link' depends on axioms: [propext, Classical.choice, Quot.sound]
# (no `sorryAx`), and the theorem has no hypothesis that proofs/generated/tools/linkgen/spec*.txt does not name.
# (The scripts trial-table.sh, build.sh, where-stops.sh and trace-file.py are used together: trial-table.sh writes a scratch table, build.sh builds
# it, where-stops.sh and trace-file.py say where a proof that does not close stops.)
# DUMP (the dump of the pill, skadump.md) and CHECK (the pickle that check.py writes, check.md) must be set.
set -eu
H=$(dirname "$(readlink -f "$0")")
HV=${HEAVY:-$H/../capped.sh}
D=${DUMP:?trial-table.sh: set DUMP to the dump of the pill (skadump.md)}; C=${CHECK:?trial-table.sh: set CHECK to the pickle of check.py (check.md)}
[ $# -ge 2 ] || { echo "usage: trial-table.sh NAME ARM..."; exit 2; }
name=X$1; shift
# NO STALE TABLE: the old second fact of this scratch table goes first.  When
# a step below fails (a syntax error of a spec file, a failed check of the first fact) nothing is left that build.sh or
# where-stops.sh could take for the table of the entries as they are now
rm -f "$H/../../Link/$name/SecondFact.lean" "$H/../../Link/$name/Dbg.lean"
two=${SECONDFACT_ARMS:-}; [ -n "$two" ] || for a in "$@"; do two="$two ${a%+}"; done
env HEAVY_SLOTS=${HEAVY_SLOTS:-16} "$HV" 6G timeout 600 python3 "$H/firstfact.py" "$D" "$C" "$name" --alone "$@" > "/tmp/try-$name.$$" 2>&1 && e=0 || e=$?
grep '^rows [0-9]\|^grown' "/tmp/try-$name.$$" | cut -c1-600 || true
# a failure of THE FIRST FACT (the check of an arm, a callee without a certificate) is shown, not hidden
if [ $e -ne 0 ]; then echo "THE FIRST FACT FAILED (firstfact.py exit $e): no table is written.  Its last lines:"; tail -8 "/tmp/try-$name.$$" | cut -c1-300; rm -f "/tmp/try-$name.$$"; exit 1; fi
rm -f "/tmp/try-$name.$$"
python3 "$H/secondfact.py" "$name" $two || { e=$?; echo "THE SECOND FACT FAILED (secondfact.py exit $e): NO table is written (the old SecondFact.lean of $name was removed: there is nothing to build or trace)"; exit 1; }
echo "build: proofs/generated/tools/linkgen/build.sh LOG proofs.generated.Link.$name.SecondFact"
