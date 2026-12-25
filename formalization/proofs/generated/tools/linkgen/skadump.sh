#!/bin/bash
# usage: skadump.sh PILL TEST.hoon OUT.jam [seconds] [nct binary]   (under a memory cap of 8G; about 20 s)
# The harness binary `nct` is the fifth argument or $SKA_NCT (see proofs/generated/tools/harness.md).
# Runs TEST.hoon (skadump.hoon) with NOTHING but the steel pill as input, like pillarms/runpill.sh,
# but the subject of the test is the pill's LIBRARY core (the tail of the vase the trap produces,
# `.*(trap [9 2 0 1])`), typed by the type the trap keeps (p.gun, axis 12 of the trap).  The test
# prints a jam as ~& chunks `[%c 0x..]` of 1024 bits with `[%bytes n]`, `[%shlo ..]`, `[%shhi ..]`
# (+shax, checked here); the jam is written to OUT.jam, the other prints go to stdout.
set -u
H=$(dirname "$(readlink -f "$0")")
P=$(readlink -f "$1"); T=$(readlink -f "$2"); OUT=$(readlink -f "$3"); S=${4:-3000}
NCT=${5:-${SKA_NCT:-}}
[ -n "$NCT" ] && [ -x "$NCT" ] || { echo "skadump.sh: set SKA_NCT to the harness binary nct (see proofs/generated/tools/harness.md)" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/skadump.XXXXXX")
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
=/  tyt=type  -:!>(*type)
=/  lty=type  !<(type [tyt +12:trp])
=/  lib=*  +:.*(trp [9 2 0 1])
[lib q:(~(mint ut lty) %noun (ream tst))]
""")
PY
ulimit -c 0
U3NC_LOOM=${U3NC_LOOM:-32} U3NC_ONLY=n U3NC_PROBE='|=(a=* .*(-.a +.a))' U3NC_PROBE_OFF=mink \
  U3NC_PROBE_FILE=$tmp/sample.bin U3NC_PROBE_SAMX=@$tmp/samx.hoon \
  timeout -s KILL "$S" "$NCT" > $tmp/out 2>&1
echo "exit $?"
[ -n "${SKADUMP_KEEP:-}" ] && cp $tmp/out "$OUT.out"
python3 - "$tmp/out" "$OUT" <<'PY'
import sys, re, hashlib
out = open(sys.argv[1], 'rb').read().decode('latin1').replace('\r', '\n')
# the harness evaluates twice: keep the first block
i = out.find('skadump-begin'); k = out.find('skadump-begin', i + 1)
blk = out[i:k if k > 0 else len(out)]
for l in re.sub(r'\[\s*%c\s+0x[0-9a-f.]+\s*\]', '', blk).split('\n'):
    if l.strip() and not l.startswith('u3n'):
        print(l[:300])
m = re.search(r'^\[%bytes ([0-9.]+)\]', blk, re.M)
s = [re.search(r'^\[%sh' + x + r' 0x([0-9a-f.]+)\]', blk, re.M) for x in ('lo', 'hi')]
if not m or not all(s):
    sys.exit("skadump: no jam:\n" + '\n'.join(out.split('\n')[-15:]))
n = int(m.group(1).replace('.', ''))
b = bytearray()
for c in re.findall(r'\[\s*%c\s+0x([0-9a-f.]+)\s*\]', blk):
    v = int(c.replace('.', ''), 16)
    assert v >> 1024 == 1, c[:40]
    b += (v & ((1 << 1024) - 1)).to_bytes(128, 'little')
assert len(b) >= n and not any(b[n:]), "chunks do not cover the jam"
b = bytes(b[:n])
lo, hi = [int(x.group(1).replace('.', ''), 16) & ((1 << 128) - 1) for x in s]
got = int.from_bytes(hashlib.sha256(b).digest(), 'little')
assert (lo | (hi << 128)) == got, "sha-256 of the chunks is not +shax of the jam"
open(sys.argv[2], 'wb').write(b)
print(f"skadump: {n} bytes, sha256 {hashlib.sha256(b).hexdigest()} (= +shax in the harness)")
PY
[ -n "${SKADUMP_KEEP:-}" ] && echo "kept $tmp" || rm -rf "$tmp"
