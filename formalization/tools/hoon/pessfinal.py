#!/usr/bin/env python3
# usage: pessfinal.py OUTDIR      then
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 600 > out.txt
#   tools/hoon/pessfinal.py --sum out.txt          (the committed result: pessfinal.txt)
# Track I5 (2026-12-01, LEDGER 10 `scc`): does the FINAL pass of +compile-scc-in pessimize?
# `member` on %done puts `(finish ~)` when need-pessimized = need-new and
# `(finish `need-pessimized)` (+coerce-soft) otherwise (nock-compilation.hoon, the end of
# `member`).  The n-ary reference (`refR` / `softR`: `finishLFCR` / `finishLFCS2`) is `(finish ~)`,
# whose need is need-new.  The instrumented library of sccloop.py (through sccfall.py) prints
# every member compile; --sum prints, per compile: the case, the bell's mug (last 5 digits), the
# mode, keep, need-new, the entry found in map-local (prev) and need-pessimized, and marks the
# %done compiles with need-pessimized /= need-new (`PESSIMIZED`): the entry of nary.cache then
# has the need need-pessimized and the blocks of +coerce-soft (`fin`: the needs of the entries
# the final pass returns).
# Cases (found by sccfall.py's random search, sccfall/cases3-0.txt, cases3-3.txt):
#   r4-9   one gate calling itself: the second %must compile finds a finer shape than the
#          first, the kept join keeps the first, the loop ends, the final pass pessimizes;
#   r5-57  two gates, `p` pessimized, `q` not.
import os, subprocess, sys
D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)
from sccloop_parse import parse, cord, lst, show

CASES = '''r4-9
++  p  |=(s=[[a=* b=*] [c=* d=*]] [[?:(.=(-.s +.s) (p [[c.s a.s] [b.s c.s]]) (p [[c.s a.s] +.s])) ?:(.=(0 (p [[c.s a.s] [b.s c.s]])) ?:(.=(a.s 0) +.s -.a.s) (p [+.s [a.s b.s]]))] (p [[a.s c.s] [a.s c.s]])])

r5-57
++  p  |=(s=[[a=* b=*] [c=* d=*]] [?:(.=(a.s c.s) (p [[a.s d.s] [d.s a.s]]) -.a.s) ?:(.=(0 (q [[a.s b.s] [a.s c.s]])) ?:(.=(s 0) (p [[a.s b.s] [b.s d.s]]) (q [[d.s a.s] [d.s b.s]])) ?:(.=(0 (p [[a.s d.s] [a.s d.s]])) (q [[d.s c.s] [b.s c.s]]) (q [[d.s b.s] [c.s b.s]])))])
++  q  |=(s=[[a=* b=*] [c=* d=*]] [[(p [[c.s a.s] [d.s b.s]]) (p [[c.s d.s] [d.s a.s]])] [[(q [[b.s a.s] [a.s d.s]]) a.s] (p [[a.s d.s] [b.s a.s]])]])
'''

if sys.argv[1] == '--sum':
    raw = open(sys.argv[2]).read().split('\n')
    ls = []; cur = None; dep = 0
    for l in raw:
        if cur is None:
            if not l.startswith('['):
                continue
            cur = ''
        cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep == 0:
            ls.append(cur.strip()); cur = None
    h = len(ls) // 2
    if ls[:h] == ls[h:]:          # runhoon prints the sequence twice
        ls = ls[:h]
    case = None; pes = 0; done = 0
    for l in ls:
        e = parse(l)
        if not isinstance(e, tuple) or isinstance(e[0], tuple):
            continue
        tag = cord(e[0])
        if tag == 'case':
            case = cord(e[1]); continue
        if tag == 'fin':         # the needs of the entries the final pass returns
            for ent in lst(e[1][1]):
                print('%-6s %05d fin       entry    %s' % (case, ent[0] % 100000, show(ent[1])))
            continue
        if tag != 'out':
            continue
        b, (mode, (kp, rest)) = e[1][1]
        nn = rest[0]; r = rest[1][1][1][1][1]      # after sur-raw sur was moved: cape prev np
        prev, np = r[1][0], r[1][1]
        mode = cord(mode)
        bad = mode == 'done' and np != nn
        done += mode == 'done'; pes += bad
        print('%-6s %05d %-4s %-4s need-new %s\n%22sprev     %s\n%22spessim.  %s%s' % (
            case, b % 100000, mode, 'keep' if kp == 0 else '', show(nn), '',
            '~' if prev == 0 else show(prev[1]), '', show(np), '   PESSIMIZED' if bad else ''))
    print('%%done compiles: %d, pessimized: %d' % (done, pes))
    sys.exit(0)

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
open(os.path.join(out, 'cases.txt'), 'w').write(CASES)
subprocess.check_call([sys.executable, os.path.join(D, 'sccfall.py'), out, os.path.join(out, 'cases.txt')])
