#!/bin/bash
# usage: tools/linkgen/wide.sh STEP...            (any directory; it works on the formalization/ it lies in)
#
# THE WHOLE-DUMP TABLE of the pill link, `lemmas/Link/Gen/Wide` (about 62 MB of generated Lean, NOT committed and
# git-ignored): regenerated from the tree alone, checked against a manifest, and built under a memory cap.  It is a
# SEPARATE AUDIT TARGET: nothing in `lemmas.Link.All` imports it, and the default `lake build` of a clean tree does
# not see it.  The modules that READ the table are the library `wide` of the lake file (`wide/Table.lean`:
# `tab_u`, `tab_ok`, `tab_cl` of the whole dump; `wide/Links.lean`: the per-row theorems), not a default target.
#
# STEPS (several may be given, they run in the order given):
#   gen        check the sha256 of pill/steel.pill and of the dump against the manifest, then make the
#              certificates (check.py --mode none --lean) and the table (gen.py NAME --wide --shards NT NR)
#   check      the generated files against the manifest: the same set of files, the same sha256 of each
#   build      `lake build` in stages (BASE STORE TREE OK TABLE LINKS), each under the cap, with its time and its
#              peak memory; the log is out-wide-NAME.txt; ends with the line `WIDE VERDICT GREEN` or `.. RED`
#   all        gen check build                         <- the audit: from a clean archive, `tools/linkgen/wide.sh all`
#   manifest   gen, then WRITE the manifest from the pill, the dump and the generated files (after a new pill, a
#              new dump or a change of the generator; commit the manifest with the change)
#   dump       remake the dump from pill/steel.pill by skadump.sh into a temporary file and compare its sha256
#              with the committed dump.  It needs the Nock interpreter binary `nct` (NOT in the tree: NCT=path).
#   newdump    the same, and REPLACE pill/skadump.jam by the result (then: `wide.sh manifest`)
#
# THE DUMP is pill/skadump.jam (1.5 MB, committed): the jam of the analysis that the compiler of the pill makes
# of itself, printed by tools/linkgen/skadump.hoon run on the pill alone.  The recorded command that makes it:
#     tools/linkgen/skadump.sh pill/steel.pill tools/linkgen/skadump.hoon OUT.jam        (= `wide.sh dump`)
# The manifest tools/linkgen/wide.manifest binds the three: the pill, the dump, every generated file.
#
# A SLICE, for a test of the script:  WIDE_NAME=XSlice WIDE_ARMS='s6/gep/$ ..' tools/linkgen/wide.sh gen build
# makes the table of the bells that the arms reach (gen.py --wide --closure) in lemmas/Link/Gen/XSlice (git-ignored
# like every Gen/X*), with no manifest of the generated files, and builds its Store, Tree, Ok and Links.
#
# ENVIRONMENT
#   WIDE_MEM      the cap of a build stage (default 40G).  Measured on the second machine: the largest single
#                 process is 10.9 GB in STORE, 4.2 GB in TREE, 17.3 GB in OK; with 6 threads under 22G two of the
#                 16 row shards of OK were killed by the cap, so the cap goes with the threads
#   WIDE_THREADS  LEAN_NUM_THREADS of the build, which is also how many files lake compiles at once (default 3)
#   WIDE_TIMEOUT  seconds for one build stage (default 5000); a stage that times out is killed with its group
#   WIDE_WRAP     a command `WRAP MEM CMD...` that runs CMD under the cap MEM, in place of this script's own
#                 systemd scope (on the shared machine: K/tools/heavy.sh, which also takes a slot; it is the
#                 default when that file exists).  WIDE_WRAP=scope forces the script's own scope.
#   WIDE_SHARDS   "NT NR" (default "24 16": the shards of the table's tree and of the rows)
#   WIDE_STAGES   the stages of `build` (default "BASE STORE TREE OK TABLE LINKS")
#
# MEASURED, 2026-12-23, second machine (12 threads, 62 GB), a clean archive, no build products, the defaults:
#   gen + check under a minute (1,832 rows, 42 files, 63 MB); BASE 240 s; STORE 282 s, 10.8 GB; TREE 795 s, 4.1 GB;
#   OK 754 s, 17.4 GB; TABLE 2 s; LINKS 1,226 s, 11.9 GB (the memory is that of the largest process): 55 minutes,
#   0 sorry, `tab_u`, `tab_ok`, `tab_cl` on `[propext]`.
#
# TO REPEAT THE AUDIT FROM A CLEAN ARCHIVE (python3, elan's lake, 40 GB of memory; no other input):
#     git archive HEAD formalization | tar -x -C DIR  &&  cd DIR/formalization  &&  tools/linkgen/wide.sh all
set -u
H=$(dirname "$(readlink -f "$0")")
F=$(readlink -f "$H/../..")
cd "$F" || exit 2
NAME=${WIDE_NAME:-Wide}
ARMS=${WIDE_ARMS:-}
SHARDS=${WIDE_SHARDS:-24 16}
DUMP=pill/skadump.jam
PILL=pill/steel.pill
MAN=tools/linkgen/wide.manifest
OUT=lemmas/Link/Gen/$NAME
LOG=$F/out-wide-$NAME.txt
HEAVY=/home/kirill/work/ska-scratch/formalization-keep/tools/heavy.sh
TOOLS="tools/linkgen/gen.py tools/linkgen/check.py tools/linkgen/skalib.py tools/nouns.py tools/pillarms/pilltab.py tools/linkgen/skadump.hoon"

# lake and lean: when they are not on the PATH (a login by ssh), elan's, or the toolchain that the file
# lean-toolchain names, in elan's directory (`leanprover/lean4:v4.33.1` is `leanprover--lean4---v4.33.1`)
if ! command -v lake > /dev/null 2>&1; then
  tc=$(sed 's|/|--|; s|:|---|' lean-toolchain 2>/dev/null)
  export PATH="$HOME/.elan/toolchains/$tc/bin:$HOME/.elan/bin:$PATH"
fi

case "$NAME" in Wide|X*) ;; *) echo "wide.sh: WIDE_NAME must be Wide or begin with X (a scratch table)"; exit 2;; esac
if [ "$NAME" = Wide ] && [ -n "$ARMS" ]; then echo "wide.sh: a slice (WIDE_ARMS) needs WIDE_NAME=X.."; exit 2; fi
if [ "$NAME" != Wide ] && [ -z "$ARMS" ]; then echo "wide.sh: WIDE_NAME=$NAME is a slice: give WIDE_ARMS"; exit 2; fi

# cap MEM CMD...: CMD under a memory cap
cap() {
  local mem=$1; shift
  local wrap=${WIDE_WRAP:-}
  [ -z "$wrap" ] && [ -x "$HEAVY" ] && wrap=$HEAVY
  if [ -n "$wrap" ] && [ "$wrap" != scope ]; then
    HEAVY_THREADS=${WIDE_THREADS:-3} "$wrap" "$mem" "$@"
  elif systemd-run --user --scope -q true 2>/dev/null; then
    LEAN_NUM_THREADS=${WIDE_THREADS:-3} systemd-run --user --scope -q -p MemoryMax="$mem" -p MemorySwapMax=0 -- "$@"
  else
    echo "wide.sh: no systemd scope here for the memory cap: set WIDE_WRAP to a command 'WRAP MEM CMD...'" >&2
    return 3
  fi
}

sha() { sha256sum "$1" | cut -d' ' -f1; }
man_get() { awk -v k="$1" -v p="$2" '$1 == k && $3 == p { print $2 }' "$MAN"; }

# the pill and the dump are the manifest's
inputs() {
  [ -f "$DUMP" ] || { echo "wide.sh: no $DUMP (make it: wide.sh newdump)"; return 1; }
  [ -f "$MAN" ] || { echo "wide.sh: no $MAN (make it: wide.sh manifest)"; return 1; }
  local e=0 f
  for f in "$PILL" "$DUMP"; do
    local k=dump; [ "$f" = "$PILL" ] && k=pill
    if [ "$(man_get $k "$f")" = "$(sha "$f")" ]; then echo "wide: $k $f = the manifest's ($(sha "$f" | cut -c1-12))"
    else echo "wide: $k $f is NOT the manifest's: sha256 $(sha "$f"), manifest $(man_get $k "$f")"; e=1; fi
  done
  [ $e -eq 0 ] || echo "wide: after a new pill: wide.sh newdump manifest, and commit the dump and the manifest"
  return $e
}

# Two runs write the same bytes (the manifest needs that): since the generator keeps every sized term alive
# (`self.sized` of gen.py; before, a size cached by `id(t)` could be read by a later term and seven runs gave four
# texts of Links.lean), the table is a function of the dump, on either machine and under Python 3.10 and 3.14.
gen() {
  local tmp; tmp=$(mktemp -d "${TMPDIR:-/tmp}/wide.XXXXXX")
  echo "wide: certificates (check.py --mode none --lean)"
  cap 8G timeout -k 5 1800 python3 tools/linkgen/check.py "$DUMP" --mode none --lean --out "$tmp/check.pickle" > "$tmp/check.txt" 2>&1
  local e=$?
  tail -3 "$tmp/check.txt" | cut -c1-200
  [ $e -eq 0 ] && [ -s "$tmp/check.pickle" ] || { echo "wide: check.py failed (exit $e)"; tail -5 "$tmp/check.txt"; rm -rf "$tmp"; return 1; }
  rm -rf "$OUT"
  echo "wide: the table (gen.py $NAME --wide ${ARMS:+--closure $ARMS }--shards $SHARDS)"
  # shellcheck disable=SC2086
  cap 8G timeout -k 5 1800 python3 tools/linkgen/gen.py "$DUMP" "$tmp/check.pickle" "$NAME" --wide ${ARMS:+--closure} $ARMS --shards $SHARDS > "$tmp/gen.txt" 2>&1
  e=$?
  grep '^rows' "$tmp/gen.txt" | cut -c1-200
  [ $e -eq 0 ] && [ -f "$OUT/Ok.lean" ] || { echo "wide: gen.py failed (exit $e)"; tail -8 "$tmp/gen.txt" | cut -c1-300; rm -rf "$tmp"; return 1; }
  rm -rf "$tmp"
  echo "wide: $OUT: $(ls "$OUT" | wc -l) files, $(du -sm "$OUT" | cut -f1) MB"
}

manifest() {
  [ "$NAME" = Wide ] || { echo "wide.sh: a slice has no manifest"; return 1; }
  {
    echo "# wide.manifest: written by 'tools/linkgen/wide.sh manifest', checked by 'wide.sh gen' (pill, dump) and"
    echo "# 'wide.sh check' (every generated file of lemmas/Link/Gen/Wide).  Lines: KIND SHA256 PATH.  The 'tool'"
    echo "# lines are the generator as it was (not checked: they say what changed when a 'file' line fails)."
    echo "args - --wide --shards $SHARDS"
    echo "python - $(python3 -c 'import platform; print(platform.python_version())')"
    echo "pill $(sha "$PILL") $PILL"
    echo "dump $(sha "$DUMP") $DUMP"
    local f
    for f in $TOOLS; do echo "tool $(sha "$f") $f"; done
    for f in $(cd "$OUT" && ls | LC_ALL=C sort); do echo "file $(sha "$OUT/$f") $f"; done
  } > "$MAN"
  echo "wide: $MAN written: $(grep -c '^file ' "$MAN") files"
}

check() {
  [ "$NAME" = Wide ] || { echo "wide: a slice has no manifest of files: check skipped"; return 0; }
  [ -d "$OUT" ] || { echo "wide: no $OUT (run: wide.sh gen)"; return 1; }
  local e=0 f
  if [ "$(awk '$1 == "args" { $1 = ""; $2 = ""; print }' "$MAN" | xargs)" != "--wide --shards $SHARDS" ]; then
    echo "wide: the manifest was made with other arguments than '--wide --shards $SHARDS'"; e=1; fi
  if ! diff <(awk '$1 == "file" { print $3 }' "$MAN" | LC_ALL=C sort) <(cd "$OUT" && ls | LC_ALL=C sort) > /dev/null; then
    echo "wide: the set of generated files is NOT the manifest's:"; e=1
    diff <(awk '$1 == "file" { print $3 }' "$MAN" | LC_ALL=C sort) <(cd "$OUT" && ls | LC_ALL=C sort) | head -10
  fi
  local n=0 bad=0
  while read -r k s p; do
    [ "$k" = file ] || continue
    n=$((n + 1))
    if [ ! -f "$OUT/$p" ] || [ "$(sha "$OUT/$p")" != "$s" ]; then bad=$((bad + 1)); [ $bad -le 8 ] && echo "wide: $OUT/$p differs from the manifest"; fi
  done < "$MAN"
  [ $bad -eq 0 ] || e=1
  if [ $e -ne 0 ]; then
    for f in $TOOLS; do [ "$(man_get tool "$f")" = "$(sha "$f")" ] || echo "wide: (the generator changed since the manifest: $f)"; done
    local pm; pm=$(awk '$1 == "python" { print $3 }' "$MAN"); local ph; ph=$(python3 -c 'import platform; print(platform.python_version())')
    [ "$pm" = "$ph" ] || echo "wide: (the manifest was made with Python $pm, this is Python $ph)"
    echo "wide: MANIFEST CHECK FAILED ($bad of $n files differ)"
  else echo "wide: manifest check passed: $n generated files, each with the manifest's sha256"; fi
  return $e
}

# stage NAME TARGET...: one `lake build` under the cap
stage() {
  local st=$1; shift
  echo "== $st: lake build $* ($(date '+%F %T'))" | tee -a "$LOG"
  local t0; t0=$(date +%s)
  cap "${WIDE_MEM:-40G}" /usr/bin/time -f "MAXRSS %M kB (the largest process)" timeout -k 5 "${WIDE_TIMEOUT:-5000}" lake build "$@" >> "$LOG" 2>&1
  local e=$?
  local line; line="TIME $st wall $(( $(date +%s) - t0 )) s exit $e $(grep '^MAXRSS' "$LOG" | tail -1)"
  echo "$line" | tee -a "$LOG"
  return $e
}

build() {
  [ -f "$OUT/Ok.lean" ] || { echo "wide: no $OUT (run: wide.sh gen)"; return 1; }
  command -v lake > /dev/null 2>&1 || { echo "wide: no lake on the PATH, and none in ~/.elan for $(cat lean-toolchain)"; return 1; }
  : > "$LOG"
  echo "wide: build of $NAME at $(git rev-parse --short HEAD 2>/dev/null || echo 'no git'), log $LOG" | tee -a "$LOG"
  local e=0 st
  for st in ${WIDE_STAGES:-BASE STORE TREE OK TABLE LINKS}; do
    case $st in
      BASE) stage BASE lemmas.Link.Readable lemmas.Pill.Arms lemmas.Link.Attr || e=1;;
      STORE) stage STORE "lemmas.Link.Gen.$NAME.Store" || e=1;;
      TREE) stage TREE "lemmas.Link.Gen.$NAME.Tree" || e=1;;
      OK) stage OK "lemmas.Link.Gen.$NAME.Ok" || e=1;;
      TABLE) if [ "$NAME" = Wide ]; then stage TABLE wide.Table || e=1; fi;;
      LINKS) if [ "$NAME" = Wide ]; then stage LINKS wide.Links || e=1; else stage LINKS "lemmas.Link.Gen.$NAME.Links" || e=1; fi;;
      *) echo "wide.sh: no stage $st"; e=1;;
    esac
    [ $e -eq 0 ] || break
  done
  local so; so=$(grep -c "declaration uses .sorry.\|sorryAx" "$LOG")
  grep -E "^error|: error" "$LOG" | head -20 | cut -c1-300
  grep "depends on axioms" "$LOG" | grep "$NAME.tab_\|Wide.tab_" | sed 's/^.*: .Formalization/Formalization/' | sort -u | cut -c1-200
  echo "sorry $so" | tee -a "$LOG"
  if [ $e -eq 0 ] && [ "$so" -eq 0 ]; then echo "WIDE VERDICT GREEN ($NAME)" | tee -a "$LOG"; else echo "WIDE VERDICT RED ($NAME)" | tee -a "$LOG"; e=1; fi
  return $e
}

dump() {
  local keep=$1 tmp; tmp=$(mktemp -d "${TMPDIR:-/tmp}/widedump.XXXXXX")
  local nct=${NCT:-/home/kirill/work/ska-scratch/nocw/nct}
  [ -x "$nct" ] || { echo "wide.sh: the dump needs the Nock interpreter binary (not in the tree): NCT=path"; return 3; }
  echo "wide: the dump from $PILL (skadump.sh; some minutes)"
  : > "$tmp/out.jam"
  cap 8G tools/linkgen/skadump.sh "$PILL" tools/linkgen/skadump.hoon "$tmp/out.jam" "${WIDE_TIMEOUT:-3000}" "$nct" > "$tmp/log" 2>&1
  grep "^skadump:\|^exit" "$tmp/log" | cut -c1-200
  [ -s "$tmp/out.jam" ] || { echo "wide: skadump.sh made no jam"; tail -5 "$tmp/log" | cut -c1-200; rm -rf "$tmp"; return 1; }
  local s; s=$(sha "$tmp/out.jam")
  if [ "$keep" = keep ]; then cp "$tmp/out.jam" "$DUMP"; echo "wide: $DUMP replaced: sha256 $s"; rm -rf "$tmp"; return 0; fi
  local e=0
  if [ -f "$DUMP" ] && [ "$s" = "$(sha "$DUMP")" ]; then echo "wide: the dump is REPRODUCED from the pill: sha256 $s"
  else echo "wide: the dump made from the pill has sha256 $s, the committed one $( [ -f "$DUMP" ] && sha "$DUMP" )"; e=1; fi
  rm -rf "$tmp"; return $e
}

[ $# -ge 1 ] || { sed -n '2,/^set -u/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'; exit 2; }
for step in "$@"; do
  case $step in
    gen) inputs && gen || exit 1;;
    check) check || exit 1;;
    build) build || exit 1;;
    all) inputs && gen && check && build || exit 1;;
    manifest) [ -f "$DUMP" ] && gen && manifest || exit 1;;
    dump) dump compare || exit 1;;
    newdump) dump keep || exit 1;;
    *) echo "wide.sh: no step $step"; exit 2;;
  esac
done
