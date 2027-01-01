#!/bin/bash
# usage: steelship.sh URBIT URBIT_REPO OUT.pill [DESK]
# Builds the steel pill on a ship, as desk/gen/steel-pill.hoon is meant to be run: a fake ~zod of the
# binary URBIT (vere) is booted from URBIT_REPO/bin/brass.pill with the Arvo of URBIT_REPO/pkg/arvo
# (a checkout of urbit/urbit), DESK (default: the desk of this repository) is committed to it as the
# desk %ska, and the product of `+ska!steel-pill` is written, jammed, to OUT.pill.  Its sha-256 is printed.
#
# The ship is driven over HTTP by the agent %lens of the base desk, as the scripts of urbit/vere do
# (boot-fake-ship.sh): a dojo command per request.  The pier is made under $TMPDIR and removed at
# the end (kept with STEELSHIP_KEEP=1; its output is boot.log there).  A few minutes: the boot from a
# brass pill is most of it, the generator compiles hoon.hoon three times.
#
# steelgen.sh builds the same pill without a ship; this script is the check that a ship gives it too.
set -euo pipefail
H=$(dirname "$(readlink -f "$0")")
URB=$(readlink -f "$1"); REPO=$(readlink -f "$2"); OUT=$(readlink -f "$3")
DESK=$(readlink -f "${4:-$H/../../../../../desk}")
for f in "$URB" "$REPO/bin/brass.pill" "$REPO/pkg/arvo/sys/hoon.hoon" "$DESK/gen/steel-pill.hoon"; do
  [ -f "$f" ] || { echo "steelship.sh: no $f" >&2; exit 2; }
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/steelship.XXXXXX")
pier=$tmp/zod
stop() {
  if [ -f "$pier/.vere.lock" ]; then kill "$(< "$pier/.vere.lock")" 2>/dev/null || true; fi
  [ -n "${STEELSHIP_KEEP:-}" ] || rm -rf "$tmp"
}
trap stop EXIT
die() { echo "steelship.sh: $*" >&2; tail -n 40 "$tmp/boot.log" >&2 || true; exit 1; }

#  the links of pkg/arvo into the other packages are followed
#
cp -RL "$REPO/pkg/arvo" "$tmp/arvo"
"$URB" --lite-boot --daemon --fake zod --bootstrap "$REPO/bin/brass.pill" --arvo "$tmp/arvo" \
  --pier "$pier" > "$tmp/boot.log" 2>&1 || die "the ship did not boot"
port=$(awk '/loopback/ {print $1}' "$pier/.http.ports")
[ -n "$port" ] || die "no loopback port"

#  lens SINK COMMAND: one dojo command; the answer is JSON, or the file itself for a pill
#
lens() {
  curl -sS --max-time 3600 --data "{\"source\":{\"dojo\":\"$2\"},\"sink\":$1}" "http://localhost:$port"
}
dojo() { lens '{"stdout":null}' "$1"; }
hood() { lens '{"app":"hood"}' "$1" > /dev/null; }
#  the size in bytes of a file of the desk %ska, as the ship has it: `449.116` is 449116
#
size() { dojo "(met 3 .^(@ %cx /=ska=$1))" | tr -cd '0-9'; }

[ "$(dojo '(add 1 2)' | tr -cd '0-9')" = 3 ] || die "the dojo does not answer"
echo "steelship: ~zod is up, $("$URB" --version 2>&1 | head -n 1)"
hood '+hood/new-desk %ska'
hood '+hood/mount /=ska='
for i in $(seq 60); do [ -d "$pier/ska" ] && break; sleep 1; done
[ -d "$pier/ska" ] || die "the desk %ska was not mounted"
rm -rf "$pier/ska"; cp -R "$DESK" "$pier/ska"
hood '+hood/commit %ska'
#  the commit is an event of its own: wait until the ship has the three files that make the pill
#
have() {
  [ "$(size /sys/hoon/hoon)" = "$(wc -c < "$DESK/sys/hoon.hoon")" ] &&
  [ "$(size /lib/nock-compilation/hoon)" = "$(wc -c < "$DESK/lib/nock-compilation.hoon")" ] &&
  [ "$(size /gen/steel-pill/hoon)" = "$(wc -c < "$DESK/gen/steel-pill.hoon")" ]
}
for i in $(seq 60); do have && break; sleep 2; done
have || die "the desk was not committed"
echo "steelship: the desk is committed, $(find "$DESK" -type f | wc -l) files"

lens '{"output-pill":"steel/pill"}' '+ska!steel-pill' > "$OUT"
[ "$(head -c 1 "$OUT" | wc -c)" = 1 ] || die "the generator gave nothing"
tr '\r' '\n' < "$tmp/boot.log" | grep 'compilation: took' | sed 's/^/steelship: /' || true
hood '+hood/exit'
for i in $(seq 60); do [ -f "$pier/.vere.lock" ] || break; sleep 1; done
echo "steelship: $(wc -c < "$OUT") bytes, sha256 $(sha256sum "$OUT" | cut -d' ' -f1)"
