#!/usr/bin/env python3
# usage: sofpush.py IN.hoon OUT.hoon     an instrumented copy of the library IN.hoon
#        sofpush.py --sum out.txt [NAME] the tally of a run, NAME the corpus (the four tallies of
#                                        2026-12-04 are sofpush.txt)
#
# Track K22, 2026-12-04 (LEDGER 10 row 7; `lemmas/Compiler/CompSofValue.lean`).  The push of `sof`
# in the direct call of `+run` (lines 4001 to 4008):
#     sof = ?&(?=(~ key) !(sound (made p sup) b-ned)
#              ?|((need-soft b-ned b-sur less.b-callee) (hinted p code) (hinted q code)))
# `sof_test` / `sof_off` prove that the pill's push is the model's test `sofTest` where the four
# gates RETURN, each asked eagerly; the Hoon asks them lazily (`?&`, `?|`).  This script checks by
# execution, at every direct call that `+run` compiles at `mono` `|`, the static facts those
# theorems take and the two places where the model's test and the push could part:
#   s t hp hq   the four gates asked EAGERLY (a crash of one stops the run: then the fact that
#               it returns fails on the corpus)
#   eq          sof = &(?=(~ key) !s |(t hp hq))        (the value `sof_value` proves)
#   void        less.b-callee is %void                  (`b.less ≠ Sock.void`, from `CodeAna`)
#   hot         the callee's ring has a hot driver      (then b-sur is [%none ~], not +callee-sure)
#   sur         b-sur = (callee-sure b-callee)          (the model's test reads `sure b`)
# One print per call: [%k22 nokey sof s t hp hq eq void hot sur].
#
#   sccreal.py OUT --hint                                   (the corpus of `Ska/SccLoopHintCheck.lean`)
#   sofpush.py OUT/lib.hoon OUT/lib-sof.hoon
#   RUNHOON_LIB=OUT/lib-sof.hoon runhoon.sh OUT/ck.hoon 900 > out.txt
#   sofpush.py --sum out.txt 'sccreal.py --hint' > tools/hoon/sofpush.txt
# The other corpora of sofpush.txt: `sccreal.py OUT` (the 18 formulas of sccloop.py) and
# `calleecomp.py OUT` (37 `%full` pokes) the same way, and `hintcalls.hoon` on the patched copy
# of desk/lib/nock-compilation.hoon (21 pokes, memo-keyed calls under hints).
# (`runhoon.sh` evaluates the driver twice, so every count is doubled.)
import re
import sys
from collections import Counter

ANCHOR = '''      =/  sof=?
        ?&  ?=(~ key)
            !(sound (made p.nomm sup) b-ned)
            ?|  (need-soft b-ned b-sur less.b-callee)
                (hinted p.nomm code.long-ska)
                (hinted q.nomm code.long-ska)
            ==
        ==
'''
PRINT = '''      ~?  !mono
        =/  s=?   (sound (made p.nomm sup) b-ned)
        =/  t=?   (need-soft b-ned b-sur less.b-callee)
        =/  hp=?  (hinted p.nomm code.long-ska)
        =/  hq=?  (hinted q.nomm code.long-ska)
        :*  %k22  ?=(~ key)  sof  s  t  hp  hq
            =(sof &(?=(~ key) !s |(t hp hq)))
            ?=(@ less.b-callee)
            ?=(^ (biff rin ~(get by jets-hot)))
            =(b-sur (callee-sure b-callee))
        ==
'''
NAMES = ['nokey', 'sof', 's', 't', 'hp', 'hq', 'eq', 'void', 'hot', 'sur']

if sys.argv[1] == '--sum':
    rows = []
    for line in open(sys.argv[2]):
        m = re.match(r'\s*\[%k22 (.*)\]\s*$', line)
        if m:
            v = m.group(1).split()
            assert len(v) == len(NAMES) and all(x in ('%.y', '%.n') for x in v), line
            rows.append(tuple(x == '%.y' for x in v))
    exits = [l.strip() for l in open(sys.argv[2]) if l.startswith('exit ')]
    print('sofpush.py --sum: the push of `sof` at every direct call compiled at `mono` `|`%s' % (', corpus ' + sys.argv[3] if len(sys.argv) > 3 else ''))
    print('run: %s; prints [%%k22 ..]: %d (both evaluations of runhoon.sh)' % (', '.join(exits), len(rows)))
    print()
    print('The four gates were asked eagerly at every one of them; the run did not crash, so each')
    print('returned at each call (also where the Hoon would not have asked it).')
    print()
    c = Counter(rows)
    print('count  ' + ' '.join('%-5s' % n for n in NAMES))
    for k, n in sorted(c.items(), key=lambda kv: (-kv[1], kv[0])):
        print('%5d  ' % n + ' '.join('%-5s' % ('&' if x else '|') for x in k))
    print()
    f = lambda p: sum(n for k, n in c.items() if p(dict(zip(NAMES, k))))
    print('eq  false (sof is not &(nokey !s |(t hp hq))):            %d' % f(lambda r: not r['eq']))
    print('void true (less.b-callee is %%void):                       %d' % f(lambda r: r['void']))
    print('hot  true (ring with a hot driver, b-sur [%%none ~]):       %d' % f(lambda r: r['hot']))
    print('sur  false (b-sur is not +callee-sure of the callee):     %d' % f(lambda r: not r['sur']))
    print('sof | at no key, by +sound & (s):                         %d' % f(lambda r: r['nokey'] and not r['sof'] and r['s']))
    print('sof | at no key, +sound | and all three | (t hp hq):      %d' % f(lambda r: r['nokey'] and not r['sof'] and not r['s']))
    print('sof & (a soft call):                                      %d' % f(lambda r: r['sof']))
    print('at a memo key (sof | with no test):                       %d' % f(lambda r: not r['nokey']))
    sys.exit(0)

src = open(sys.argv[1]).read()
assert src.count(ANCHOR) == 1, src.count(ANCHOR)
open(sys.argv[2], 'w').write(src.replace(ANCHOR, ANCHOR + PRINT))
