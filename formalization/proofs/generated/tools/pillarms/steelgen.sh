#!/bin/bash
# usage: steelgen.sh OUT.pill [DESK] [bug]
# Builds the steel pill the way desk/gen/steel-pill.hoon does, without a ship: the BODY of that
# generator (everything from `=/  ride-our` on) is run by the kernel of the vere test harness
# (the binary `nct`, U3NC_PROBE_SAMX: plain u3n) on the texts of DESK/sys/hoon.hoon and
# DESK/lib/nock-compilation.hoon (DESK defaults to the desk of this repository), with `bug`
# `|` unless the third argument is given.  The two scries of the generator are the only lines
# replaced.  The jam of the product leaves the harness as ~& prints of 16-byte chunks; its
# sha-256 is printed by the same run (+shax) and compared with the file written.  About 30 s,
# capped at 4G (the launcher $HEAVY, default ../capped.sh).  The harness binary `nct` is $SKA_NCT (see proofs/generated/tools/harness.md).
#
# The pill is [%steel nok tap ~].  `tap` is the trap of +swat and keeps the hoon.hoon core that
# ran +swat: DESK/sys/hoon.hoon as the kernel that runs the generator compiles it (`ride-our`),
# not that kernel's own hoon.hoon.  Run with the harness's kernel and with the
# ivory pill of urbit develop 258dc7712f (U3NC_IVORY=that.pill is passed through) it gives the same
# pill byte for byte, and the kept core is the noun the old generator's pills kept (hoon.hoon
# compiled by itself).
set -eu
H=$(dirname "$(readlink -f "$0")")
HV=${HEAVY:-$H/../capped.sh}
NCT=${SKA_NCT:-}
[ -n "$NCT" ] && [ -x "$NCT" ] || { echo "steelgen.sh: set SKA_NCT to the harness binary nct (see proofs/generated/tools/harness.md)" >&2; exit 2; }
OUT=$(readlink -f "$1")
DESK=$(readlink -f "${2:-$H/../../../../../desk}")
BUG=${3:+&}; BUG=${BUG:-|}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/steelgen.XXXXXX")
trap '[ -n "${STEELGEN_KEEP:-}" ] || rm -rf "$tmp"' EXIT
python3 - "$DESK" "$tmp" "$BUG" <<'PY'
import sys
D, tmp, bug = sys.argv[1:4]
hon = open(D + '/sys/hoon.hoon', 'rb').read()
lib = open(D + '/lib/nock-compilation.hoon', 'rb').read()
gen = open(D + '/gen/steel-pill.hoon').read()
body = gen[gen.index("=/  ride-our"):]
d = lambda n: f"{n:,}".replace(',', '.')
open(tmp + '/sample.bin', 'wb').write(hon + lib)
open(tmp + '/samx.hoon', 'w').write(f"""\
=/  hon=@t  (cut 3 [0 {d(len(hon))}] sam)
=/  lib=@t  (cut 3 [{d(len(hon))} {d(len(lib))}] sam)
=/  bug=?  {bug}
=/  new=[%steel p=(list)]
""" + '\n'.join('  ' + l for l in body.split('\n')) + """
=/  j=@  (jam new)
~&  [%bytes (met 3 j)]
=/  h=@  (shax j)
~&  [%shlo `@ux`(con (lsh [7 1] 1) (end 7 h))]
~&  [%shhi `@ux`(con (lsh [7 1] 1) (rsh 7 h))]
=/  n=@  (met 7 j)
=/  i=@  0
|-
?:  =(i n)  [0 [1 0]]
~&  [%c `@ux`(con (lsh [7 1] 1) (cut 7 [i 1] j))]
$(i +(i))
""")
PY
ulimit -c 0
U3NC_LOOM=32 U3NC_ONLY=n U3NC_PROBE='|=(a=* .*(-.a +.a))' \
  U3NC_PROBE_FILE=$tmp/sample.bin U3NC_PROBE_SAMX=@$tmp/samx.hoon \
  "$HV" 4G timeout -s KILL 600 "$NCT" > $tmp/out 2>&1 || true
python3 - "$tmp/out" "$OUT" <<'PY'
import sys, re, hashlib
out = open(sys.argv[1], 'rb').read().decode('latin1').replace('\r', '\n')
m = re.search(r'^\[%bytes ([0-9.]+)\]', out, re.M)
s = [re.search(r'^\[%sh' + k + r' 0x([0-9a-f.]+)\]', out, re.M) for k in ('lo', 'hi')]
if not m or not all(s):
    sys.exit("steelgen: the generator did not run:\n" + '\n'.join(out.split('\n')[-12:]))
n = int(m.group(1).replace('.', ''))
b = bytearray()
for c in re.findall(r'^\[%c 0x([0-9a-f.]+)\]', out, re.M):
    v = int(c.replace('.', ''), 16)
    assert v >> 128 == 1, c
    b += (v & ((1 << 128) - 1)).to_bytes(16, 'little')
assert len(b) >= n and not any(b[n:]), "chunks do not cover the jam"
b = bytes(b[:n])
lo, hi = [int(x.group(1).replace('.', ''), 16) & ((1 << 128) - 1) for x in s]
want = lo | (hi << 128)
got = int.from_bytes(hashlib.sha256(b).digest(), 'little')
assert want == got, "sha-256 of the chunks is not +shax of the jam"
open(sys.argv[2], 'wb').write(b)
print(f"steelgen: {n} bytes, sha256 {hashlib.sha256(b).hexdigest()} (= +shax in the harness)")
PY
