#!/usr/bin/env python3
"""trapneed.py (track X11, 2026-12-05, TEST ONLY; tally `trapneed.txt`): the conjunct the twins leave
NOT EVALUATED at the pairs that came into the soft class through a `%mean` with a COMPUTED trap.

Track K46 made the soft disjunct's `M` "a constant, OR `OneCallOk` at the trap's bell and a need":
at a `%mean` with no constant the trap's bell `c` must have an entry of the table (`D c`) with a
need.  `cov.py` evaluates `D c` only where `c` is also a direct callee of the nomm (it attaches the
table to the `%x4c` / `%x4d` records of calls) and says NOT EVALUATED elsewhere: 6 one-bell, 13
member pairs of `all` (`cov.py --sum`), 19 table pairs (`cov.py --gate`).  No new print is needed:
the table IS printed.  `regone.py`'s `%x4e`, after each case, lists every key of `nary.cache` with
its need and sure need (its `E_PRINT`), and the skeleton's `fac` of every `%mean` carries the trap's
bell and the flag `nary` (`nary.cache` has it).  This script reads them at the trap (it does not
change `cov.py`, `regone.py`, `gatetab.py`; it imports `cov.py` read only, to take the same pairs):

  trapneed.py --sum NAME=all.out ..     OneStat / MemDoneStat pairs of a `regone.py --members` run:
                                        the pairs whose `cov.onestat` notes the trap's table entry as
                                        not evaluated; at each such trap (no constant, not a member,
                                        not a direct callee) `D c` = an entry of the `%x4e` table
                                        printed after the case, and its need
  trapneed.py --gate NAME=gate.out ..   OneTabCls pairs (`gatetab.py --kept` + `cov.py --gatelib`):
                                        the pairs `cov.py --gate` notes.  The table of `OneTabCls`
                                        (`tabOf`, `lemmas/Glue/TabOf.lean`) is over the domain `D`,
                                        "has an `sccs.cache` entry" at the gate: the trap's bell must
                                        be in `D` (a row `%n6r` of the gate) with a code entry.  Also
                                        printed: the flag `nary` of the trap's `fac` (`%x8g`, the
                                        gate's `nary.cache` at the ENTRY of `+compile-unary`) beside
                                        `cached` of the pair's own bell: where `c` itself has no
                                        `nary.cache` entry there (gatetab.py compiles it under
                                        `+mule` for its prints), its trap has none either

A pair where the conjunct fails is printed with `FAILS` (the class would admit a pair its link cannot
serve).
"""
import os, re, sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cov              # noqa: E402  (read only: load, onestat, TAGS; first: it sets the memory limit, regone lowers it)
import regcorpus as RC  # noqa: E402
import regone as R1     # noqa: E402

NE_SUM = 'M: `D c` and a need at the trap of a `%mean` with no constant (its table entry is not printed)'
NE_GATE = 'a table need at the trap of a `%mean` with no constant (the soft class)'


def traps(nm):
    """the `%mean` nodes with no constant (the second disjunct of `M` is asked there): their `fac`"""
    return [x[4] for x in R1.nodes(nm) if x[0] == 'mean' and not (x[3] and x[4]['pure'])]


def tables(path):
    """the `%x4e` table printed after each case, attached to the `%x4m` / `%x4l` records before it,
    in the order of those records (cov.load's `comps`)"""
    ev, _ = RC.events(path)
    out = []; pend = []
    for tag, n in ev:
        if tag in ('x4m', 'x4l'):
            pend.append(len(out)); out.append(None)
        elif tag == 'x4e':
            tab = {e[0]: (e[1][0], e[1][1]) for e in RC.lst(n[1])}
            for i in pend:
                out[i] = tab
            pend = []
    return out


def sum_side(name, path):
    comps, _, ends, twice, _ = cov.load(path)
    tabs = tables(path)
    assert len(tabs) == len(comps), (len(tabs), len(comps))
    print('== %s (%s)%s' % (name, path.split('/')[-1], ', two equal evaluations, the first kept' if twice else ''))
    for kind, cname in (('one', 'OneStat (one-bell %done compile)'), ('mem', 'MemDoneStat (member %done compile)')):
        res = Counter(); fails = []; ntrap = 0; nouts = 0
        for c, tab in zip(comps, tabs):
            if c['kind'] != kind:
                continue
            memb = {x[3][1]['c'] for x in R1.nodes(c['nm']) if x[0] == 'n2' and x[3] is not None and x[3][1]['ins']}
            ins, d1, d2, ne = cov.onestat(c['nm'], c['dyn'], c['drop'], lambda m: m in memb, ends)
            if NE_SUM not in ne:
                continue
            res['pairs'] += 1
            res['inside' if ins else 'outside'] += 1
            direct = {d['c'] for d in c['dyn'] + c['drop']}
            bad = []
            for f in traps(c['nm']):
                if not f['code'] or f['c'] in memb or f['c'] in direct:
                    continue      # cov.py evaluates these (or the disjunct failed before)
                ntrap += 1
                if tab is None:
                    bad.append((f['c'], 'no table printed after the case'))
                elif f['c'] not in tab:
                    bad.append((f['c'], 'no entry of nary.cache at the trap after the case'))
                else:
                    nouts += f['nary']
            if bad:
                fails.append((c, bad))
            else:
                res['holds'] += 1
        print('%s: pairs with the trap not evaluated by cov.py %d (inside %d, outside %d); traps %d; '
              '`D c` and a need at the trap HOLD at %d pairs, FAIL at %d'
              % (cname, res['pairs'], res['inside'], res['outside'], ntrap, res['holds'], len(fails)))
        print('  (of the traps, `nary.cache` had the entry already when the compile started: %d)' % nouts)
        for c, bad in fails:
            print('  FAILS: case %s, S %d, bell %d: %s' % (c['case'], c['s'], c['b'], bad))


def gate_side(name, path):
    num = lambda x: int(x.replace('.', ''))
    for t in cov.TAGS:
        RC.TAGS[RC.dots(RC.atom(t))] = t
    # the rows of gatetab.py, read as `cov.py --gate` reads them
    rows = []; first = None; case = 'boot'
    crx = re.compile(r'\s*\[%s ([0-9.]+)\]\s*$' % re.escape(RC.dots(RC.atom('case'))))
    for line in open(path):
        m = crx.match(line)
        if m:
            case = RC.cord(num(m.group(1)))
            continue
        m = re.match(r'\s*\[%n6r (\S+) (\S+) \[%(one|oops|loop|none) (\S+) (\S+) (\S+) (\S+)\] (\S+) (\S+)\]\s*$', line)
        if m:
            key = (num(m.group(1)), num(m.group(2)))
            if first is None:
                first = key
            elif key == first and len(rows) > 1:
                break
            rows.append(dict(case=case, func=key[0], c=key[1], kind=m.group(3), cached=m.group(8) == '%.y'))
    dom = {}
    for r in rows:
        dom.setdefault(r['func'], {})[r['c']] = r
    ev, twice = RC.events(path)
    sk = [n for t, n in ev if t == 'x8g']
    ones = [r for r in rows if r['kind'] in ('one', 'oops')]
    assert len(sk) >= len(ones), (len(sk), len(ones))
    res = Counter(); fails = []; ntrap = 0
    for r, n in zip(ones, sk):
        f, (c, (rin, s)) = n
        assert (f, c) == (r['func'], r['c'])
        nm = R1.dec(s)
        if not R1.soft_form(True, True, nm):
            continue
        tr = traps(nm)
        if not tr:
            continue      # cov.py: every `%mean` has a constant, nothing noted
        res['pairs'] += 1
        bad = []
        for fa in tr:
            ntrap += 1
            d = dom[f].get(fa['c'])
            if not fa['code']:
                bad.append((fa['c'], 'no code entry'))
            elif d is None or d['kind'] == 'none':
                bad.append((fa['c'], 'the trap is not in the domain D (no sccs.cache entry at the gate)'))
            res['nary %s, own %s' % ('y' if fa['nary'] else 'n', 'y' if r['cached'] else 'n')] += 1
        if bad:
            fails.append((r, bad))
        else:
            res['holds'] += 1
    print('== %s (%s)%s' % (name, path.split('/')[-1], ', two equal evaluations, the first kept' if twice else ''))
    print('OneTabCls: pairs with a `%%mean` with no constant in the soft shape (cov.py notes them) %d; traps %d; '
          'the trap in D with a code entry HOLDS at %d pairs, FAILS at %d' % (res['pairs'], ntrap, res['holds'], len(fails)))
    print('  the gate\'s nary.cache at its entry, (trap, the pair\'s own bell): %s' % ', '.join(
        '%s: %d' % (k, v) for k, v in sorted(res.items()) if k.startswith('nary')))
    for r, bad in fails:
        print('  FAILS: case %s, gate %d, bell %d: %s' % (r['case'], r['func'], r['c'], bad))


if __name__ == '__main__':
    mode = sys.argv[1]
    for a in sys.argv[2:]:
        name, path = a.split('=', 1)
        (sum_side if mode == '--sum' else gate_side)(name, path)
