#!/usr/bin/env python3
"""gatetab.py (track N6, 2026-12-04; LEDGER 10 row 7): which disjunct of `CalleeHSDSw` does every
bell take that the field `table` of the gate record (`GateRest8` / `GateRestH`,
`lemmas/Glue/UnaryGate8.lean`) quantifies over, at the domain `D := "has an sccs.cache entry"`
(N5's choice, `Glue/OneStatTab.lean`), and is a one-bell callee's nomm in the class of
`OneTabCls`?

  gatetab.py IN.hoon OUT.hoon        an instrumented copy of the library IN.hoon
  gatetab.py --kept IN.hoon OUT.hoon (track K36) the same, `soft` being the shape with kept `%11`
                                     cell tags (`softForm true`, the shape of `OneTabCls`)
  gatetab.py --sum NAME=out.txt ..   the tally (the committed one is gatetab.txt)

Two prints.

(1) At the ENTRY of `+compile-unary` (the gate the record is about), for the key `func` and every
entry `[c s]` of `sccs.cache` (the cache the gate got: the poke's `+scc-of func` has run):
  [%n6r (mug func) (mug c) kind soft hint dir key cached self]
  kind    %one   `s` is `[c ~ ~]` and `c` is not in `(calls c)`      (the disjunct `OneCalleeS`)
          %loop  otherwise, with a code entry                        (the loop disjunct)
          %none  `c` has no code entry                               (no disjunct can hold)
  for %one, with `nm` the nomm `+inlined` returns for `c` at the gate's cache:
  soft    `softShape true nm`  (`lemmas/Ska/SoftShape.lean`, clause by clause, with the compiler's
          own `+safe-nomm`, `$hint-static`, `$hint-dynamic`; track K37: with the clause of `%6`;
          track K38: the direct call `[%2 [%0 1] [%1 f] [~ b ~]]` at either flag, the flag `&`
          is "not under `%next`", the test of `%6` at `&`; tracks K40, K41: `%3`, `%4`, `%5` at
          either flag, so the flag is read by `%6` alone)
  hint    `HintOkM nm`         (`lemmas/Compiler/CompRunHintMeanClass.lean`: no `%10` at axis 0);
          with `--kept` (track K37, a correction) AND `meanKonst .. isSome` at every `%mean`
          (track K44: with `--kept` the print `soft` was `softForm true true nm` AND that same test;
          track K46: `soft` is the shape alone again, and the shape has every `%mean`: the `M` of the
          soft disjunct of `OneTabCls` is "a constant, or a need of the table at the trap's bell",
          and no print has the table's need of a trap)
  dir     the keyless direct calls of `nm`;  key  its direct calls with a memo key
  cached  `c` has a `nary.cache` entry;  self  `c` is `func`
  A one-bell bell with a keyless direct call and no `nary.cache` entry (a callee that `+inlined`
  put into its callers is compiled nowhere by the pokes) is COMPILED HERE, under `+mule`, by
  `+compile-scc` on `[c ~ ~]` from the gate's cache, so that its test is pushed (print (2)); the
  product is dropped.  kind is %oops where that compile crashed.
(2) In `+run`, after the push of `sof`, at `mono` `|` (the n-ary compiles; `b` is the bell the
door compiles):
  [%n6s (mug b) ?=(~ key) sof]
The tally joins them: `OneTabCls` asks, in the hinted class, the value `|` of the test at every
keyless direct call, and in the soft class no value (track K38; it asked `&`).  So a one-bell bell is
  IN  (hinted)   `hint`, and every print (2) of its compiles with no key has sof `|`
  IN  (soft)     `soft`
  OUT            otherwise (a soft call in a nomm that is not of the soft shape, or no class)
  (track K53: `OneTabCls` is the soft class alone, and the hinted class is inside it by the
  theorem `Glue.oneTabCls_of_hinted`: with `--kept` `hint` implies `soft`, so the tally above is
  "IN iff `soft`" and "hinted" is a sub-count; the value of the test is no longer part of the class)
  not compiled   `dir` > 0 and the run compiled the bell nowhere at `mono` `|` (its test was not
                 pushed: the class is decided by shape only, `hint` / `soft` are printed)

  sccreal.py OUT --hint ; gatetab.py OUT/lib.hoon OUT/lib-gt.hoon
  RUNHOON_LIB=OUT/lib-gt.hoon runhoon.sh OUT/ck.hoon 900 > hint.txt        (through heavy.sh)
  (the same with `sccreal.py OUT` and `calleecomp.py OUT`)
  gatetab.py --sum 'sccreal.py --hint=hint.txt' 'sccreal.py=real.txt' 'calleecomp.py=cc.txt'
(`runhoon.sh` evaluates the driver twice; the tally reads the first evaluation only, up to the
second print of the first gate's first row.)
"""
import re
import sys
from collections import Counter, defaultdict

GATE_ANCHOR = '''  ^-  [[straight (map bell straight)] cache=comp-cache]
  =/  args  +<
  %-  road-pure  |.
'''
GATE_PRINT = '''  ^-  [[straight (map bell straight)] cache=comp-cache]
  =/  args  +<
  =/  n6-subs
    |=  n=nomm
    ^-  (list nomm)
    =|  out=(list nomm)
    |-  ^-  (list nomm)
    =.  out  [n out]
    ?-    n
        [^ *]      $(n +.n, out $(n -.n))
        [%0 *]     out
        [%1 *]     out
        [%2 *]     $(n q.n, out $(n p.n))
        [%3 *]     $(n p.n)
        [%4 *]     $(n p.n)
        [%5 *]     $(n q.n, out $(n p.n))
        [%6 *]     $(n r.n, out $(n q.n, out $(n p.n)))
        [%7 *]     $(n q.n, out $(n p.n))
        [%10 *]    $(n q.n, out $(n q.p.n))
        [%11 *]    ?@  p.n  $(n q.n)
                   $(n q.n, out $(n q.p.n))
        [%12 *]    $(n q.n, out $(n p.n))
        [%mean *]  $(n q.n, out $(n p.n))
    ==
  =/  n6-soft
    |=  [dn=? n=nomm]
    ^-  ?
    ?+    n  |
        [%3 *]   $(dn |, n p.n)
        [%4 *]   $(dn |, n p.n)
        [%5 *]   &($(dn |, n p.n) $(dn |, n q.n))
        [%6 *]   &(dn $(n p.n) $(n q.n) $(n r.n))
        [^ *]    &($(dn |, n -.n) $(dn |, n +.n))
        [%0 *]   &
        [%1 *]   &
        [%2 *]
      &($(dn |, n p.n) $(dn |, n q.n))
        [%7 *]   &($(n q.n) $(dn |, n p.n))
        [%10 *]  &(!=(0 p.p.n) $(dn |, n q.p.n) $(dn |, n q.n))
        [%12 *]  &($(dn |, n p.n) $(dn |, n q.n))
        [%11 *]
      ?@  p.n  &(!?=(hint-static p.n) $(n q.n))
      &(!?=(hint-dynamic p.p.n) ?|((safe-nomm q.p.n) $(dn |, n q.p.n)) $(n q.n))
    ==
  =/  n6-rows=(list [c=bell s=(set bell)])  ~(tap by sccs.cache)
  =/  n6-done=@
    |-  ^-  @
    ?~  n6-rows  0
    =/  c=bell  c.i.n6-rows
    =/  s=(set bell)  s.i.n6-rows
    =/  row
      ?.  (~(has by code.long-ska) c)  [%none | | 0 0]
      ?.  &(=(s (~(put in *(set bell)) c)) !(~(has in (~(gut by calls.long-ska) c ~)) c))
        [%loop | | 0 0]
      =/  nm=nomm  -:(inlined c long-ska jets-hot cache)
      =/  l=(list nomm)  (n6-subs nm)
      =/  dir=@  (lent (skim l |=(x=nomm ?=([%2 * * ~ * ~] x))))
      =/  frc=?
        ?:  |(=(0 dir) (~(has by nary.cache) c))  &
        =/  x  (mule |.((compile-scc (~(put in *(set bell)) c) long-ska jets-hot cache)))
        ?=(%& -.x)
      :*  ?:(frc %one %oops)
          (n6-soft & nm)
          (levy l |=(x=nomm ?!(?=([%10 [%0 *] *] x))))
          dir
          (lent (skim l |=(x=nomm ?=([%2 * * ~ * ^] x))))
      ==
    ~&  [%n6r (mug func) (mug c) row (~(has by nary.cache) c) =(c func)]
    $(n6-rows t.n6-rows)
  %-  road-pure  |.
'''
SOF_ANCHOR = '''      =/  sof=?
        ?&  ?=(~ key)
            !(sound (made p.nomm sup) b-ned)
            ?|  (need-soft b-ned b-sur less.b-callee)
                (hinted p.nomm code.long-ska)
                (hinted q.nomm code.long-ska)
            ==
        ==
'''
SOF_PRINT = '''      ~?  !mono  [%n6s (mug b) ?=(~ key) sof]
'''


def num(x):
    return int(x.replace('.', ''))


def flag(x):
    assert x in ('%.y', '%.n'), x
    return x == '%.y'


def read(path):
    """The rows of the FIRST evaluation: gates in order, each a list of rows, and the sof prints."""
    gates = []          # [func, [row..]]
    sofs = defaultdict(list)
    first = None
    for line in open(path):
        m = re.match(r'\s*\[%n6r (\S+) (\S+) \[%(one|oops|loop|none) (\S+) (\S+) (\S+) (\S+)\] (\S+) (\S+)\]\s*$', line)
        if m:
            func, c = num(m.group(1)), num(m.group(2))
            row = dict(c=c, kind=m.group(3), soft=flag(m.group(4)), hint=flag(m.group(5)), dir=num(m.group(6)),
                       key=num(m.group(7)), cached=flag(m.group(8)), self=flag(m.group(9)))
            if first is None:
                first = (func, c)
            elif (func, c) == first and len(gates) > 1:
                break           # the second evaluation starts
            if not gates or gates[-1][0] != func or any(r['c'] == c for r in gates[-1][1]):
                gates.append([func, []])
            gates[-1][1].append(row)
            continue
        m = re.match(r'\s*\[%n6s (\S+) (\S+) (\S+)\]\s*$', line)
        if m:
            sofs[num(m.group(1))].append((flag(m.group(2)), flag(m.group(3))))
        elif '%n6' in line:
            raise SystemExit('unread line: ' + line)
    exits = [l.strip() for l in open(path) if l.startswith('exit ')]
    return gates, sofs, exits


def cls(row, sofs):
    """The column of a one-bell row."""
    seen = [s for (nokey, s) in sofs.get(row['c'], []) if nokey]
    if row['dir'] > 0 and not seen:
        return 'not compiled (%s)' % ('soft shape' if row['soft'] else 'HintOkM' if row['hint'] else 'no class')
    if row['hint'] and not any(seen):
        return 'IN hinted'
    if row['soft']:     # track K38: the soft class asks no value of `sof` (it asked `&` at every print)
        return 'IN soft'
    return 'OUT (%s)' % ('no class' if not row['hint'] else 'a soft call, not of the soft shape')


if sys.argv[1] == '--sum':
    print('gatetab.py --sum, 2026-12-04 (track N6): the disjunct of `CalleeHSDSw` per (gate, bell of sccs.cache)')
    print('and the class of `OneTabCls` at the one-bell bells (see the header of the script).')
    tot = Counter()
    for arg in sys.argv[2:]:
        name, path = arg.split('=', 1)
        gates, sofs, exits = read(path)
        pairs = Counter()
        bells = {}
        outs = set()
        for func, rows in gates:
            for r in rows:
                k = r['kind'] if r['kind'] not in ('one', 'oops') else 'one: ' + cls(r, sofs)
                if r['kind'] != 'oops':
                    pairs[k] += 1
                    bells[r['c']] = k
                if r['kind'] == 'oops':
                    k = 'one: THE FORCED COMPILE CRASHED'
                    pairs[k] += 1
                    bells[r['c']] = k
                if k.startswith('one: OUT'):
                    outs.add(r['c'])
        print()
        print('== corpus %s (run: %s)' % (name, ', '.join(exits)))
        print('gates (entries of +compile-unary): %d; pairs (gate, bell of sccs.cache): %d; distinct bells: %d' %
              (len(gates), sum(pairs.values()), len(bells)))
        hk = sum(1 for func, rows in gates for r in rows if r['self'])
        print('the key itself is in sccs.cache at %d of %d gates' % (hk, len(gates)))
        bc = Counter(bells.values())
        print('  %-52s %7s %7s' % ('disjunct / class', 'pairs', 'bells'))
        for k in sorted(pairs):
            print('  %-52s %7d %7d' % (k, pairs[k], bc[k]))
            tot[k] += pairs[k]
        ones = [r for func, rows in gates for r in rows if r['kind'] in ('one', 'oops')]
        print('  one-bell pairs: no direct call %d, keyless direct calls %d, a call with a memo key %d' %
              (sum(1 for r in ones if r['dir'] == 0 and r['key'] == 0), sum(1 for r in ones if r['dir'] > 0),
               sum(1 for r in ones if r['key'] > 0)))
        print('  sof prints (n-ary compiles, first evaluation): %d, of them sof & : %d' %
              (sum(len(v) for v in sofs.values()), sum(1 for v in sofs.values() for (_, s) in v if s)))
        if outs:
            print('  OUT bells (mug): ' + ' '.join(str(b) for b in sorted(outs)))
    print()
    print('== all corpora, pairs')
    for k in sorted(tot):
        print('  %-52s %7d' % (k, tot[k]))
    sys.exit(0)

# --kept (track K36): the print `soft` is the shape WITH kept `%11` cell tags, `softForm true` of
# `lemmas/Ska/SoftShape.lean` (K30), which is the shape `OneTabCls` asks; without the option it is
# the shape of track N6 (`softForm false`: a kept dynamic hint is outside), as committed.
KEPT = '--kept' in sys.argv
if KEPT:
    sys.argv.remove('--kept')
    OLD11 = '      &(!?=(hint-dynamic p.p.n) ?|((safe-nomm q.p.n) $(dn |, n q.p.n)) $(n q.n))\n'
    NEW11 = ('      ?|  &(!?=(hint-dynamic p.p.n) ?|((safe-nomm q.p.n) $(dn |, n q.p.n)) $(n q.n))\n'
             '          &(?=(hint-dynamic p.p.n) $(dn |, n q.n) $(dn |, n q.p.n))\n'
             '      ==\n')
    assert GATE_PRINT.count(OLD11) == 1
    GATE_PRINT = GATE_PRINT.replace(OLD11, NEW11)
    # track K51: with `kp` a KEPT atom tag (`hint-static`) is of the shape, its formula at the flag `|`
    OLD11S = '      ?@  p.n  &(!?=(hint-static p.n) $(n q.n))\n'
    NEW11S = ('      ?@  p.n\n'
              '        ?|  &(!?=(hint-static p.n) $(n q.n))\n'
              '            &(?=(hint-static p.n) $(dn |, n q.n))\n'
              '        ==\n')
    assert GATE_PRINT.count(OLD11S) == 1
    GATE_PRINT = GATE_PRINT.replace(OLD11S, NEW11S)
    # track K51: with `%12` in the base text and `%mean` under `--kept` every case of `nomm` has a line, so the
    # default of the `?+` is never reached (hoon: mint-vain); under `--kept` the switch is a `?-`
    OLDSW = '    ?+    n  |\n        [%3 *]   $(dn |, n p.n)\n'
    NEWSW = '    ?-    n\n        [%3 *]   $(dn |, n p.n)\n'
    assert GATE_PRINT.count(OLDSW) == 1
    GATE_PRINT = GATE_PRINT.replace(OLDSW, NEWSW)
    # track K43: with `kp` a `%6` is of the shape under `%next` too (`(dn || kp)`), its three parts
    # at the flag of the whole
    OLD6 = '        [%6 *]   &(dn $(n p.n) $(n q.n) $(n r.n))\n'
    NEW6 = '        [%6 *]   &($(n p.n) $(n q.n) $(n r.n))\n'
    assert GATE_PRINT.count(OLD6) == 1
    GATE_PRINT = GATE_PRINT.replace(OLD6, NEW6)
    # track K37, a CORRECTION (X8's finding): the print `hint` is the hinted disjunct's shape as
    # `OneTabCls` states it, `HintOkM nm` AND `meanKonst .. isSome` at every `%mean` (the trap has
    # a constant `k` and its bell a pure code entry); before, `HintOkM` alone, which counted a
    # `%mean` with a computed trap inside (43 for 62 outside on `all`).
    OLDH = '          (levy l |=(x=nomm ?!(?=([%10 [%0 *] *] x))))\n'
    MEANS = ('              %+  levy  l\n'
             '              |=  x=nomm\n'
             '              ?.  ?=([%mean *] x)  &\n'
             '              =/  e  (~(get by code.long-ska) b.x)\n'
             '              &(?=(^ k.x) ?=(^ e) pure.u.e)\n'
             '          ==\n')
    NEWH = '          ?&  (levy l |=(x=nomm ?!(?=([%10 [%0 *] *] x))))\n' + MEANS
    assert GATE_PRINT.count(OLDH) == 1
    GATE_PRINT = GATE_PRINT.replace(OLDH, NEWH)
    # track K44: the constant `%mean` is of the shape where `kp` holds (`softForm`'s line), its two
    # parts at the flag `|`; and the soft disjunct of `OneTabCls` asks `meanKonst .. isSome` at every
    # `%mean` as the hinted one does (it asked nothing), so the print `soft` tests it too
    # track K47: the indirect call `[%2 p q ~]` is of the shape at either `kp` (the line of `n6-soft` above, in the
    # base text: `softForm`'s line does not read `kp`), its two parts at the flag `|`
    # track K50: the base text's `%2` line is `softForm`'s two lines of track K50 (an ATOM memo key at `[%0 1]`,
    # `[%1 f]`; the keyless direct call at any `p`, `q`, beside the indirect call, the parts at the flag `|`)
    # track K52: the base text's `%2` line is ONE line (every `%2`, at any `info`: the parts at the flag `|`)
    OLD2 = '      &($(dn |, n p.n) $(dn |, n q.n))\n'
    # track K46: `%mean` with a computed trap is of the shape too (the line no longer reads `k.n`), and
    # the soft disjunct's `M` is "a constant, OR a need of the table at the trap's bell"; no print has
    # the table's need of a trap, so the print `soft` is the shape alone again (`cov.py` counts the
    # nomms with such a `%mean` as "not evaluated")
    NEW2 = OLD2 + '        [%mean *]  &($(dn |, n p.n) $(dn |, n q.n))\n'
    assert GATE_PRINT.count(OLD2) == 1
    GATE_PRINT = GATE_PRINT.replace(OLD2, NEW2)
src = open(sys.argv[1]).read()
assert src.count(GATE_ANCHOR) == 1, src.count(GATE_ANCHOR)
assert src.count(SOF_ANCHOR) == 1, src.count(SOF_ANCHOR)
src = src.replace(GATE_ANCHOR, GATE_PRINT).replace(SOF_ANCHOR, SOF_ANCHOR + SOF_PRINT)
open(sys.argv[2], 'w').write(src)
