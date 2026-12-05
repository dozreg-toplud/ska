#!/usr/bin/env python3
"""k54facts.py (track X14, 2026-12-05, TEST ONLY; tally `k54facts.txt`): two facts that track K54 executed in a
scratch run only (its report, sections 1.1 and 2 (c)), as a committed tally over the registered sets.

(a) F.2.  At a KEYLESS compiled call of a member to a MEMBER in the `%done` pass, the sure need the test of
    `sof` reads (`b-sur`, line 3997; regone.py's print `%x4c`) is the callee's entry of `sure.cache` after the
    case (regone.py's end table `%x4e`).  Both are compared as mugs of the need nouns, as `cov.py` does.  A call
    where they differ is a finding of the first rank.
(b) THE CALLEES THE PILL NEVER COMPILES.  A direct call of a `%done` compile whose callee has no entry of
    `nary.cache` after the case: a DROPPED call (line 3966, `%x4d`: a pure callee, its product unused; the
    test stands before the read of the need) or a compiled call with a CELL memo key (line 3985: the need is
    `this`, `+callee-need` is not run).  The classes ask a need of the model's table there (K54 1.1).  With
    `--lib`, a scratch copy of the library forces the pill's own `(callee-need b-callee)` under `+mule` at
    each such call (K54's print, `[%k54u S b c key kind in-scc ok]`, `ok` 0 when it returns); the forced
    compile is not kept (`+mule` discards its state), but its own prints are records of compiles the real
    run never makes, so the forced run serves the `%k54u` records only.  A forced compile that crashes or
    does not return (a run cut by its time limit) is a finding of the first rank.

Usage (from formalization/tools/hoon; OUT a directory, B the library; the stacked library of `cov.py`):
  python3 regcorpus.py --driver OUT/ck.hoon --cases CASES; python3 regcorpus.py B OUT/l1.hoon
  python3 regone.py OUT/l1.hoon OUT/l2.hoon OUT/ck.hoon OUT/ck-all.hoon --members
  python3 sweepcls.py OUT/l2.hoon OUT/l3.hoon; python3 loopleaf.py OUT/l3.hoon OUT/lib.hoon
  python3 k54facts.py --lib OUT/lib.hoon OUT/lib-m2.hoon
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/ck-all.hoon 3400 > OUT/all.out
  heavy.sh 4G env RUNHOON_LIB=OUT/lib-m2.hoon runhoonreg.sh OUT/ck-all.hoon 3400 > OUT/m2.out
  python3 k54facts.py --scc loopscc.hoon OUT/loopscc.hoon      (and loopmem.hoon: the end table `%x4e`
      printed after each case, which the committed drivers do not print)
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoon.sh OUT/loopscc.hoon 900 > OUT/scc.out   (lib-m2: m2-scc.out)
  python3 k54facts.py --sum NAME=OUT/all.out[=OUT/m2.out] ..
      NAME a set of regport.py (the records of its cases), or any other name (every record of the file)
"""
import os, re, sys
from collections import Counter
D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)

A_DROP = ('        ~?  !mono\n          ^-  *\n'
          '          [%x4d (mug scc) (mug b) (mug b-callee) ?~(key 0 ?@(u.key 1 2)) x4t]\n')
P_DROP = ('        ~?  &(!mono !(~(has by nary.cache.gen) b-callee))\n          ^-  *\n'
          '          [%k54u (mug scc) (mug b) (mug b-callee) ?~(key 0 ?@(u.key 1 2)) 0 (~(has in scc) b-callee) '
          '-:(mule |.((callee-need b-callee)))]\n')
A_CELL = '        ?:  ?=([~ ^] key)  [this+~ gen]\n        (callee-need b-callee)\n'
P_CELL = ('      ~?  &(!mono ?=([~ ^] key) !(~(has by nary.cache.gen) b-callee))\n        ^-  *\n'
          '        [%k54u (mug scc) (mug b) (mug b-callee) 2 1 (~(has in scc) b-callee) '
          '-:(mule |.((callee-need b-callee)))]\n')


def lib(i, o):
    s = open(i).read()
    assert s.count(A_DROP) == 1 and s.count(A_CELL) == 1, 'anchors (regone.py --members first)'
    s = s.replace(A_DROP, P_DROP + A_DROP).replace(A_CELL, A_CELL + P_CELL)
    open(o, 'w').write(s)


def scc(i, o):
    """The end table `%x4e` after each case of loopscc.hoon / loopmem.hoon (each case pokes a state of its own;
    each SCC of the `-cold` case of loopscc.hoon is compiled on a cold cache: its table is that compile's)."""
    s = open(i).read()
    def pr(nary, sure, ind=''):
        return ''.join(ind + l + '\n' for l in (
            '~&  ^-  *', '    :+  %x4e  0', '    %+  turn  ~(tap by ' + nary + ')', '    |=  [k=bell s=straight]',
            '    =/  u  (~(get by ' + sure + ') k)', '    [(mug k) (mug need.s) ?~(u (mug [%none ~]) (mug u.u))]'))
    st = lambda w: pr('nary.cache.' + w, 'sure.cache.' + w)
    if 'cold-loops' in s:
        reps = [('=/  r0  (poke:k0 [%full [5 hc] od.i.cmds])\n', st('state:+.r0')),
                ('=/  r1  (poke:k0 [%full [5 hc] ev.i.cmds])\n', st('state:+.r1')),
                ('=.  k  +.r2\n', st('state:+.r2')),
                ('  =/  r  (compile-scc-in scc [code jets calls]:lon jets-hot.st cold)\n', pr('nary.cache.r', 'sure.cache.r', '  '))]
    else:
        reps = [('=/  r0  (poke:k0 [%full [5 hc] fol.i.cmds])\n', st('state:+.r0'))]
    for a, p in reps:
        assert s.count(a) == 1, a
        s = s.replace(a, a + p)
    open(o, 'w').write(s)


def forced(path):
    """The %k54u records of a forced run: (case, S, b, c, key, kind, in-scc) -> ok."""
    import regcorpus as RC
    t = str(RC.atom('k54u')); tc = str(RC.atom('case'))
    out = {}; case = None
    for l in open(path, errors='replace'):
        l = l.replace('.', '')
        m = re.match(r'\[(\d+) (.*)', l)
        if not m: continue
        if m.group(1) == tc:
            x = m.group(2).strip().rstrip(']').split()
            case = RC.cord(int(x[0].lstrip('['))) if x else None
        elif m.group(1) == t:
            v = m.group(2).replace(']', '').split()
            out.setdefault((case, int(v[0]), int(v[1]), int(v[2]), int(v[3]), int(v[4])), []).append(int(v[6]))
    return out


def summ(args):
    import cov
    import regone as R1
    import regport
    P = print
    tot = Counter()
    for a in args:
        f = a.split('=')
        name, path = f[0], f[1]
        m2 = forced(f[2]) if len(f) > 2 else None
        comps, sweeps, ends, twice, sccs = cov.load(path)
        if name in regport.SETS:
            keep = set(regport.SETS[name])
            comps = [c for c in comps if c['case'] in keep]
        P()
        P('== %s (%s%s)%s, %d `%%done` compiles' % (name, path.split('/')[-1], ', forced: ' + f[2].split('/')[-1] if m2 is not None else '',
                                               ', two equal evaluations, the first kept' if twice else '', len(comps)))
        if not ends:
            P('  NO END TABLE in the file: nothing evaluated'); continue
        # (a) F.2, as cov.py --sum: keyless compiled calls of a member (`mem`) to a member of its SCC
        mc = [(c, d) for c in comps if c['kind'] == 'mem' for d in c['dyn'] if d['key'] == 0 and any(
            x[0] == 'n2' and x[3] and x[3][1]['ins'] and x[3][1]['c'] == d['c'] for x in R1.nodes(c['nm']))]
        noend = [(c, d) for c, d in mc if d['end'] is None]
        bad = [(c, d) for c, d in mc if d['end'] is not None and d['end'][1] != d['sur']]
        P('  (a) keyless compiled calls of a member to a MEMBER: %d (sof & %d; in %d compiles): b-sur IS the final '
          '`sure.cache` entry at %d, DIFFERENT at %d, no end entry at %d' % (
              len(mc), sum(1 for c, d in mc if d['sof']), len({(c['s'], c['b'], c['frame']) for c, d in mc}),
              len(mc) - len(bad) - len(noend), len(bad), len(noend)))
        for c, d in bad:
            P('    FINDING (a): case %s, S %d, bell %d, callee %d, sof %s, b-sur mug %d, end entry mug %d' % (
                c['case'], c['s'], c['b'], d['c'], '&' if d['sof'] else '|', d['sur'], d['end'][1]))
        for c, d in noend:
            P('    no end entry: case %s, S %d, bell %d, callee %d' % (c['case'], c['s'], c['b'], d['c']))
        tot['a'] += len(mc); tot['a=' ] += len(mc) - len(bad) - len(noend); tot['a!'] += len(bad)
        # (b) the calls whose callee has no nary.cache entry after the case
        un = [(c, d, 'dropped') for c in comps for d in c['drop'] if d['end'] is None] + \
             [(c, d, 'compiled') for c in comps for d in c['dyn'] if d['key'] == 2 and d['end'] is None]
        P('  (b) calls whose callee the pill never compiles: %d (dropped %d, compiled with a cell key %d), '
          'callees %d' % (len(un), sum(1 for x in un if x[2] == 'dropped'), sum(1 for x in un if x[2] == 'compiled'),
                          len({d['c'] for c, d, k in un})))
        tot['b'] += len(un)
        for c, d, k in sorted(un, key=lambda x: (x[0]['case'], x[1]['c'])):
            key = ('none', 'atom', 'CELL')[d['key']]
            r = ''
            if m2 is not None:
                kind = 0 if k == 'dropped' else 1
                hits = [v for (cs, s, b, cc, ky, kd), v in m2.items()
                        if (cs, s, b, cc, kd) == (c['case'], c['s'], c['b'], d['c'], kind)]
                oks = [o for v in hits for o in v]
                if not oks:
                    r = ', forced: NO RECORD'
                else:
                    r = ', forced `(callee-need b-callee)`: %s (%d record%s)' % (
                        'RETURNS' if all(o == 0 for o in oks) else 'CRASHES', len(oks), '' if len(oks) == 1 else 's')
                    tot['bf'] += 1; tot['bok'] += all(o == 0 for o in oks)
            P('    case %s, bell %d (S %d, %s), %s, key %s, callee %d%s' % (
                c['case'], c['b'], c['s'], 'member' if c['kind'] == 'mem' else 'one-bell', k, key, d['c'], r))
    P()
    P('== TOTAL: (a) %d calls, b-sur the final entry at %d, different at %d; (b) %d calls the pill never compiles, '
      'forced at %d, returns at %d' % (tot['a'], tot['a='], tot['a!'], tot['b'], tot['bf'], tot['bok']))


if __name__ == '__main__':
    if sys.argv[1] == '--lib':
        lib(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == '--scc':
        scc(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    else:
        print(__doc__)
