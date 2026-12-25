#!/bin/bash
# usage: runpill.sh PILL TEST.hoon [seconds]
# Runs the Hoon expression in TEST.hoon with NOTHING but the steel pill as input: the kernel is
# the pill's own hoon.hoon (its inner trap `tap`, run), and the subject of the test is
#   [typ=type kernel]
# where `typ` is the type of the library's core as the pill's trap keeps it (`p.gun` of +swat,
# hoon.hoon line 11600: the trap's payload holds `gun = [type nock]` of its eager +mint).
# The pill is [%steel nok trap ~]; the trap's battery is
#   [11 [%memo 1 0] [0 12] 2 [7 [7 [0 60] 9 2 0 1] 0 3] 0 13]
# (checked here), so p.gun is at axis 12 of the trap, q.gun at 13 and the inner tap at 60.
# Output: the ~& prints of the test, on stdout.  The expression must produce an atom.
# Capped at 3G (capped.sh).  The harness binary `nct` is $SKA_NCT (see proofs/generated/tools/harness.md).
set -u
NCT=${SKA_NCT:-}
[ -n "$NCT" ] && [ -x "$NCT" ] || { echo "runpill.sh: set SKA_NCT to the harness binary nct (see proofs/generated/tools/harness.md)"; exit 2; }
H=$(dirname "$(readlink -f "$0")")
F=$(readlink -f "$H/../../../..")
P=$(readlink -f "$1"); T=$(readlink -f "$2"); S=${3:-300}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/runpill.XXXXXX")
python3 - "$P" "$T" "$tmp" <<'PY'
import sys
P, T, tmp = sys.argv[1:4]
pil = open(P, 'rb').read()
tst = open(T, 'rb').read()
d = lambda n: f"{n:,}".replace(',', '.')
open(tmp + '/sample.bin', 'wb').write(pil + tst)
open(tmp + '/samx.hoon', 'w').write(f"""\
=/  pil=*  (cue (cut 3 [0 {d(len(pil))}] sam))
=/  tst=@t  (cut 3 [{d(len(pil))} {d(len(tst))}] sam)
=/  trp=*  +14:pil
?>  =(+2:trp [11 [%memo 1 0] [0 12] 2 [7 [7 [0 60] 9 2 0 1] 0 3] 0 13])
=/  hon=*  .*(+60:trp [9 2 0 1])
=/  tyt=type  -:!>(*type)
=/  kty=type  !<(type [tyt -.hon])
=/  lty=type  !<(type [tyt +12:trp])
=/  sub=vase  [[%cell [%face %typ tyt] kty] [lty +.hon]]
[q.sub q:(~(mint ut p.sub) %noun (ream tst))]
""")
PY
ulimit -c 0
U3NC_LOOM=32 U3NC_ONLY=n U3NC_PROBE='|=(a=* .*(-.a +.a))' U3NC_PROBE_OFF=mink \
  U3NC_PROBE_FILE=$tmp/sample.bin U3NC_PROBE_SAMX=@$tmp/samx.hoon \
  "$F/proofs/generated/tools/capped.sh" -m 3G timeout -s KILL "$S" "$NCT" > $tmp/out 2>&1
echo "exit $?"
tr '\r' '\n' < $tmp/out | grep -v '^$' | awk '/arms off|registered cores/{f=1;next} f' | grep -v "^u3n\|slogs\|probe sample\|^test"
rm -rf "$tmp"
