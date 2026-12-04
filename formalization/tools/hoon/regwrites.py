#!/usr/bin/env python3
"""regwrites.py (track K35, 2026-12-04, TEST ONLY): every WRITE of `nary.cache` and of
`sure.cache` during the pokes of the corpus with registered cores (`regcorpus.py`), keyed by
bell, and every READ of a callee's need and `sure` by a compile.  The executed side of `henv`
(`Glue.sccLoopOut_of_soft2T`: the table's `env` is the need and the `sure` the loop leaves at
its members) and of the field `AgreeIP` of `QK`: is an entry final once the `+compile-scc-in`
that made it has returned?

The Hoon text has ONE write of `nary.cache` inside a poke (`final` of `+compile-scc-in`:
`c(nary (~(uni by nary.c) m))`) and ONE of `sure.cache` (`member`: `(~(put by sure.cache) b
sur)`, at every compile of a member: `%may`, `%must`, `%done`); `%jets` and `%fast` pokes and
`+load` delete (the corpus has none of them: one state, `jets-hot` `~`, caches kept).  The
driver's snapshot after each case (`%k35e`) is compared with the replay of the logged writes,
so a write that the text search missed, or a cache that was dropped, shows.

  regwrites.py IN.hoon OUT.hoon CKIN.hoon CKOUT.hoon
      an instrumented copy of a library (only these prints; it can be applied on top of
      regcorpus.py / regone.py, no anchor of theirs is cut) and of a driver of
      `regcorpus.py --driver`
  regwrites.py --sum out.txt [-v]            the table (committed: regwrites.txt)

The prints (raw nouns, bells and values as mugs, a loobean `0` is yes, a unit is `~` or `[~ v]`):
  [%k35i S hit]                 `+compile-scc-in` entered; `hit`: every member is in `nary.cache`
  [%k35o S entries]             it returns: per member `[b nary need sure]` of the cache it returns
  [%k35n S entries]             `final`, THE write of `nary.cache`: per member `[b old new need]`
                                (`old` the entry the cache had, a unit)
  [%k35m S b mode keep]         `member` entered (after `+inlined`)
  [%k35s S b mode keep was new] `member`, THE write of `sure.cache` (`was` a unit)
  [%k35u S func]                `+compile-unary` before its whole-subject run
  [%k35g S b c in-scc need]     `+callee-need` returned (a read of the callee's need: of
                                `nary.cache`, of the nested compile, or of `map-local` / `top`)
  [%k35r S b c in-scc has sure] `+callee-sure` (a read of `sure.cache`; `has`: an entry is there)
  [%k35e nam nary sure]         the driver, after each case: `[b straight need]` of every key of
                                `nary.cache`, `[b sure]` of every key of `sure.cache`
"""
import os, re, sys, resource
from collections import Counter, OrderedDict, defaultdict

resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
sys.setrecursionlimit(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regcorpus as RC

A_CSI = '''  ^-  [(map bell straight) cache=comp-cache]
  ?:  (levy ~(tap in scc) ~(has by nary.cache))
'''
P_CSI = '''  ^-  [(map bell straight) cache=comp-cache]
  ~&  ^-(* [%k35i (mug scc) (levy ~(tap in scc) ~(has by nary.cache))])
  =;  k35-res=[m=(map bell straight) cache=comp-cache]
    ~&  ^-  *
        :+  %k35o  (mug scc)
        %+  turn  ~(tap in scc)
        |=  k=bell
        =/  n  (~(get by nary.cache.k35-res) k)
        =/  u  (~(get by sure.cache.k35-res) k)
        [(mug k) ?~(n ~ [~ (mug u.n)]) ?~(n ~ [~ (mug need.u.n)]) ?~(u ~ [~ (mug u.u)])]
    k35-res
  ?:  (levy ~(tap in scc) ~(has by nary.cache))
'''
A_FIN = '      [m c(nary (~(uni by nary.c) m))]\n'
P_FIN = '''      ~&  ^-  *
          :+  %k35n  (mug scc)
          %+  turn  ~(tap by m)
          |=  [k=bell s=straight]
          =/  o  (~(get by nary.c) k)
          [(mug k) ?~(o ~ [~ (mug u.o)]) (mug s) (mug need.s)]
'''
A_MEM = RC.A_MEM
P_MEM = '    ~&  ^-(* [%k35m (mug scc) (mug b) mode keep])\n'
A_SURE = '    =.  sure.cache  (~(put by sure.cache) b sur)\n'
P_SURE = '''    ~&  ^-  *
        [%k35s (mug scc) (mug b) mode keep ?~(was ~ [~ (mug u.was)]) (mug sur)]
'''
A_UNARY = RC.A_UNARY
P_UNARY = '  ~&  ^-(* [%k35u (mug scc) (mug func)])\n'
A_NEED = '''    =/  rin=(unit ring)  (~(get by call.cole.jets.long-ska) b-callee)
    ?^  j=(biff rin ~(get by jets-hot))  [need.u.j gen]
'''
P_NEED = '''    =;  k35-r=[n=need-ordered g=_gen]
      ~&  ^-  *
          [%k35g (mug scc) (mug b) (mug b-callee) (~(has in scc) b-callee) (mug n.k35-r)]
      k35-r
    ^-  [need-ordered _gen]
'''
A_SUR = '    (~(gut by sure.cache.gen) b-callee [%none ~])\n'
P_SUR = '''    ~&  ^-  *
        :*  %k35r  (mug scc)  (mug b)  (mug b-callee)
            (~(has in scc) b-callee)
            (~(has by sure.cache.gen) b-callee)
            (mug (~(gut by sure.cache.gen) b-callee [%none ~]))
        ==
'''
#  (anchor, text, where): 'b' before the anchor, 'a' after it, 'r' in place of it
PATCHES = [(A_CSI, P_CSI, 'r'), (A_FIN, P_FIN, 'b'), (A_MEM, P_MEM, 'a'), (A_SURE, P_SURE, 'b'),
           (A_UNARY, P_UNARY, 'b'), (A_NEED, P_NEED, 'b'), (A_SUR, P_SUR, 'b')]
E_ANCHOR = '$(cases t.cases)\n'
E_PRINT = '''~&  ^-  *
    :^  %k35e  nam.i.cases
      %+  turn  ~(tap by nary.cache.state)
      |=([k=bell s=straight] [(mug k) (mug s) (mug need.s)])
    %+  turn  ~(tap by sure.cache.state)
    |=([k=bell s=*] [(mug k) (mug s)])
'''
NAMES = ('k35i', 'k35o', 'k35n', 'k35m', 'k35s', 'k35u', 'k35g', 'k35r', 'k35e')
MODES = {RC.atom(t): t for t in ('may', 'must', 'done')}
NONE = None                 # the mug of `[%none ~]` is not known here: read off the data


def unit(n):
    return None if n == 0 else n[1]


# ---------------------------------------------------------------- reading a run
def load(path):
    flt = None              # no case filter: the state is one, a case reads what the cases before wrote
    for t in NAMES:
        RC.TAGS[RC.dots(RC.atom(t))] = t
    ev, twice = RC.events(path)
    out = []; case = None
    for tag, n in ev:
        if tag == 'case':
            case = RC.cord(n)
            out.append(('case', case))
            continue
        if tag not in NAMES:
            continue
        if flt and case is not None and ((flt[0] == '+') != case.startswith(flt[1])):
            continue
        out.append((tag, n))
    return out, twice, flt


def summ(path, verbose):
    ev, twice, flt = load(path)
    P = print
    case = None
    cases = []
    stack = []                       # open `+compile-scc-in`: dict(S, hit, cur, mem)
    unary = None                     # (S, func) of the whole-subject run in progress
    nary = {}; sure = {}             # the replay of the writes
    fin = {}                         # bell -> (nary, need, sure, case, seq) at the return of its loop
    finS = {}                        # bell -> the SCC it was final in
    loopof = {}                      # bell -> seq of the loop run that is writing it (open)
    C = Counter()
    nwrites = defaultdict(list)      # bell -> [(case, new, need)]
    swrites = defaultdict(list)      # bell -> [(case, mode, keep, was, new, loopseq)]
    bad = []                         # findings
    reads = []                       # (case, kind, ctxmode, S, b, c, ins, val, has)
    depths = Counter(); seq = 0
    runs = []                        # loop runs: dict(seq, S, case, depth, members, inprog)
    snaps = OrderedDict()
    for tag, n in ev:
        if tag == 'case':
            case = n; cases.append(n)
            assert not stack, ('open compile at a case start', case)
            unary = None
            continue
        if tag == 'k35i':
            S, hit = n
            seq += 1
            fr = dict(S=S, hit=(hit == 0), cur=None, seq=seq, case=case,
                      depth=sum(1 for f in stack if not f['hit']), unary=unary is not None,
                      inprog=[f['S'] for f in stack if not f['hit']])
            stack.append(fr)
            C['csi'] += 1
            C['csi hit' if fr['hit'] else 'csi loop run'] += 1
            if not fr['hit']:
                depths[fr['depth']] += 1
                if fr['depth'] >= 1:
                    C['loop runs with a bell in progress (nested)'] += 1
                elif fr['unary']:
                    C['loop runs under a whole-subject run, no bell in progress'] += 1
                else:
                    C['loop runs at the top (the poked bell\'s SCC)'] += 1
        elif tag == 'k35m':
            S, b, mode, keep = RC.tup(n, 4)
            fr = stack[-1]
            assert fr['S'] == S and not fr['hit'], ('member outside its loop', n)
            fr['cur'] = (b, MODES[mode], keep == 0)
            if MODES[mode] != 'done':
                fr['swept'] = True
            C['member compiles %' + MODES[mode]] += 1
        elif tag == 'k35s':
            S, b, mode, keep, was, new = RC.tup(n, 6)
            fr = stack[-1]
            assert fr['S'] == S and fr['cur'] and fr['cur'][0] == b, ('sure write outside its compile', n)
            was = unit(was)
            C['sure.cache writes'] += 1
            if sure.get(b) != was:
                bad.append(('SURE-WAS', case, b, 'the entry read (%s) is not the last written (%s)' % (was, sure.get(b))))
            if b in fin:
                C['sure.cache writes at a bell whose loop has returned'] += 1
                if fin[b][2] != new:
                    bad.append(('SURE-AFTER-RETURN', case, b, 'final %s, rewritten %s by SCC %s mode %s' % (
                        fin[b][2], new, S, MODES[mode])))
            if was is None:
                C['sure.cache writes, first of the key'] += 1
            elif was == new:
                C['sure.cache writes, same value (inside the key\'s own loop)'] += 1
            else:
                C['sure.cache writes, ANOTHER value (inside the key\'s own loop)'] += 1
                C['.. of them at mode %' + MODES[mode]] += 1
            swrites[b].append((case, MODES[mode], keep == 0, was, new, fr['seq']))
            sure[b] = new
            fr['cur'] = None
        elif tag == 'k35n':
            S, ents = n
            fr = stack[-1]
            assert fr['S'] == S and not fr['hit'], ('nary write outside its loop', n)
            for e in RC.lst(ents):
                b, old, new, need = RC.tup(e, 4)
                old = unit(old)
                C['nary.cache writes (keys)'] += 1
                if nary.get(b, (None,))[0] != old:
                    bad.append(('NARY-OLD', case, b, 'the entry replaced (%s) is not the last written' % (old,)))
                if old is not None:
                    C['nary.cache writes over an entry'] += 1
                    bad.append(('NARY-REWRITE', case, b, 'old %s new %s%s' % (old, new, ' (same)' if old == new else ' DIFFERENT')))
                if b in fin:
                    bad.append(('NARY-AFTER-RETURN', case, b, 'final %s new %s' % (fin[b][0], new)))
                nwrites[b].append((case, new, need))
                nary[b] = (new, need)
        elif tag == 'k35o':
            S, ents = n
            fr = stack.pop()
            assert fr['S'] == S, ('unbalanced return', n)
            mem = []
            for e in RC.lst(ents):
                b, na, ne, su = RC.tup(e, 4)
                na, ne, su = unit(na), unit(ne), unit(su)
                mem.append(b)
                if na is None:
                    bad.append(('NO-ENTRY-AT-RETURN', case, b, 'nary.cache lacks the member'))
                if su is None:
                    C['returns with no sure.cache entry at a member'] += 1
                    if not fr['hit']:
                        bad.append(('NO-SURE-AT-RETURN', case, b, 'a loop run left no sure.cache entry'))
                if nary.get(b, (None, None)) != (na, ne) or sure.get(b) != su:
                    bad.append(('RETURN-NOT-REPLAY', case, b, 'returned (%s %s %s), written (%s %s)' % (
                        na, ne, su, nary.get(b), sure.get(b))))
                if b in fin:
                    C['returns at a bell final before (a hit)' if fr['hit'] else 'LOOP RUNS at a bell final before'] += 1
                    if fin[b][:3] != (na, ne, su):
                        bad.append(('CHANGED-AFTER-RETURN', case, b, 'final %s, now %s (SCC %s, %s)' % (
                            fin[b][:3], (na, ne, su), S, 'hit' if fr['hit'] else 'loop run')))
                    if not fr['hit']:
                        bad.append(('SECOND-LOOP-RUN', case, b, 'SCC %s compiled again (first in case %s)' % (S, fin[b][3])))
                else:
                    if fr['hit']:
                        bad.append(('HIT-NOT-FINAL', case, b, 'a hit at a bell no logged loop run returned'))
                    fin[b] = (na, ne, su, case, fr['seq'])
                    finS[b] = S
            if not fr['hit']:
                fr['members'] = mem
                runs.append(fr)
                C['members of loop runs'] += len(mem)
        elif tag == 'k35u':
            unary = n
            assert not stack
            C['whole-subject runs (+compile-unary)'] += 1
        elif tag in ('k35g', 'k35r'):
            if tag == 'k35g':
                S, b, c, ins, val = RC.tup(n, 5); has = None
            else:
                S, b, c, ins, has, val = RC.tup(n, 6); has = (has == 0)
            if stack:
                fr = stack[-1]
                assert fr['S'] == S and fr['cur'] and fr['cur'][0] == b, ('read outside its compile', n, fr)
                ctx = fr['cur'][1]
            else:
                assert unary is not None and unary == (S, b), ('read outside a compile', n, unary)
                ctx = 'unary'
            reads.append((case, tag, ctx, S, b, c, ins == 0, val, has))
        elif tag == 'k35e':
            nam, na, su = RC.tup(n, 3)
            sn = {e[0]: (e[1][0], e[1][1]) for e in RC.lst(na)}
            ss = {e[0]: e[1] for e in RC.lst(su)}
            snaps[RC.cord(nam)] = (len(sn), len(ss))
            C['snapshots'] += 1
            if not flt:
                if sn != nary:
                    d = [k for k in set(sn) | set(nary) if sn.get(k) != nary.get(k)]
                    bad.append(('SNAPSHOT-NARY', case, d[0], '%d keys differ from the replay of the writes' % len(d)))
                if ss != sure:
                    d = [k for k in set(ss) | set(sure) if ss.get(k) != sure.get(k)]
                    bad.append(('SNAPSHOT-SURE', case, d[0], '%d keys differ from the replay of the writes' % len(d)))
                for b, v in fin.items():
                    if sn.get(b) != v[:2] or ss.get(b) != v[2]:
                        bad.append(('SNAPSHOT-FINAL', case, b, 'final %s, in the state (%s %s)' % (v[:3], sn.get(b), ss.get(b))))
                if set(sn) != set(ss):
                    bad.append(('SNAPSHOT-KEYS', case, 0, 'nary.cache and sure.cache have other key sets'))
    assert not stack
    # the reads against the final entries
    R = Counter(); rbad = []
    for case_, tag, ctx, S, b, c, ins, val, has in reads:
        what = 'need' if tag == 'k35g' else 'sure'
        where = 'member of the SCC' if ins else 'outside callee'
        key = '%s, %s, at %s' % (what, where, ctx if ctx == 'unary' else '%' + ctx)
        R[key] += 1
        if c not in fin:
            R[key + ': NO FINAL ENTRY'] += 1
            rbad.append((key, case_, b, c, val, None))
            continue
        want = fin[c][1] if what == 'need' else fin[c][2]
        if val == want:
            R[key + ': the final value'] += 1
        else:
            R[key + ': ANOTHER value'] += 1
            if has is False:
                R[key + ': .. with no entry yet'] += 1
            rbad.append((key, case_, b, c, val, want))
    multi_n = [b for b, w in nwrites.items() if len(w) > 1]
    multi_s_same_loop = sum(1 for b, w in swrites.items() if len(set(x[4] for x in w)) > 1)
    multi_s_loops = [b for b, w in swrites.items() if len(set(x[5] for x in w)) > 1]
    P('regwrites.py --sum %s%s' % (os.path.basename(path), '' if not flt else ':%s%s' % flt))
    P('the run printed its records %s; %d cases: %s' % ('twice (two evaluations, equal; the first is read)' if twice else 'once',
                                                          len(cases), ' '.join(cases)))
    P()
    P('1. `+compile-scc-in`')
    for k in ('csi', 'csi hit', 'csi loop run', 'loop runs at the top (the poked bell\'s SCC)',
              'loop runs under a whole-subject run, no bell in progress',
              'loop runs with a bell in progress (nested)', 'members of loop runs',
              'whole-subject runs (+compile-unary)', 'member compiles %may', 'member compiles %must',
              'member compiles %done'):
        P('  %-62s %6d' % (k, C[k]))
    P('  %-62s %s' % ('loop runs by the number of loops open around them',
                      ' '.join('%d:%d' % kv for kv in sorted(depths.items()))))
    P('  %-62s %6d' % ('loop runs that go through the sweeps', sum(1 for r in runs if r.get('swept'))))
    P('  %-62s %6d' % ('.. of them nested (a bell in progress)', sum(1 for r in runs if r.get('swept') and r['depth'] >= 1)))
    P('  %-62s %6d' % ('loop runs of an SCC of more than one bell', sum(1 for r in runs if len(r['members']) > 1)))
    P('  %-62s %6d' % ('.. of them nested (a bell in progress)', sum(1 for r in runs if len(r['members']) > 1 and r['depth'] >= 1)))
    P()
    P('2. the writes of `nary.cache` (`final`)')
    P('  %-62s %6d' % ('writes (keys)', C['nary.cache writes (keys)']))
    P('  %-62s %6d' % ('distinct keys', len(nwrites)))
    P('  %-62s %6d' % ('KEYS WRITTEN MORE THAN ONCE', len(multi_n)))
    P('  %-62s %6d' % ('.. with another value', sum(1 for b in multi_n if len(set(x[1] for x in nwrites[b])) > 1)))
    P('  %-62s %6d' % ('writes over an entry the cache had', C['nary.cache writes over an entry']))
    P()
    P('3. the writes of `sure.cache` (`member`)')
    for k in ('sure.cache writes', 'sure.cache writes, first of the key',
              'sure.cache writes, same value (inside the key\'s own loop)',
              'sure.cache writes, ANOTHER value (inside the key\'s own loop)', '.. of them at mode %may',
              '.. of them at mode %must', '.. of them at mode %done',
              'sure.cache writes at a bell whose loop has returned'):
        P('  %-62s %6d' % (k, C[k]))
    P('  %-62s %6d' % ('distinct keys', len(swrites)))
    P('  %-62s %6d' % ('keys written with more than one value', multi_s_same_loop))
    P('  %-62s %6d' % ('KEYS WRITTEN BY MORE THAN ONE LOOP RUN', len(multi_s_loops)))
    P()
    P('4. an entry after the `+compile-scc-in` that made it returned (keys: %d)' % len(fin))
    for k in ('returns at a bell final before (a hit)', 'LOOP RUNS at a bell final before',
              'returns with no sure.cache entry at a member'):
        P('  %-62s %6d' % (k, C[k]))
    kinds = Counter(x[0] for x in bad)
    for k in ('NARY-REWRITE', 'NARY-AFTER-RETURN', 'SURE-AFTER-RETURN', 'CHANGED-AFTER-RETURN', 'SECOND-LOOP-RUN',
              'HIT-NOT-FINAL', 'NO-ENTRY-AT-RETURN', 'NO-SURE-AT-RETURN', 'RETURN-NOT-REPLAY', 'NARY-OLD', 'SURE-WAS',
              'SNAPSHOT-NARY', 'SNAPSHOT-SURE', 'SNAPSHOT-FINAL', 'SNAPSHOT-KEYS'):
        P('  %-62s %6d' % ('finding ' + k, kinds[k]))
    nest = [r for r in runs if r['depth'] >= 1]
    P('  %-62s %6d' % ('members of NESTED loop runs', sum(len(r['members']) for r in nest)))
    P('  %-62s %6d' % ('.. written again after the nested run returned',
                      sum(1 for r in nest for b in r['members']
                          if len(nwrites[b]) > 1 or any(x[5] != r['seq'] for x in swrites[b]))))
    P('  the snapshots (`nary.cache` keys, `sure.cache` keys) after each case%s:' % (
        '' if not flt else ' (not compared: a filter is on)'))
    P('   ' + ' '.join('%s %d/%d' % (k, v[0], v[1]) for k, v in snaps.items()))
    P()
    P('5. the reads by a compile, against the entry at the return of the callee\'s loop')
    base = sorted(k for k in R if ':' not in k)
    for k in base:
        P('  %-44s %6d  final %6d  another %6d  (no entry yet %d)  no final entry %d' % (
            k, R[k], R[k + ': the final value'], R[k + ': ANOTHER value'], R[k + ': .. with no entry yet'],
            R[k + ': NO FINAL ENTRY']))
    P()
    out_bad = [x for x in rbad if 'outside' in x[0] or 'unary' in x[0] or '%done' in x[0]]
    P('6. VERDICT')
    P('  a key of `nary.cache` written twice with another value:            %s' % (
        'NONE' if not any(len(set(x[1] for x in nwrites[b])) > 1 for b in multi_n) else 'FOUND'))
    P('  a key of `nary.cache` written twice at all:                        %s' % ('NONE' if not multi_n else 'FOUND'))
    P('  a key of `sure.cache` written by two loop runs:                    %s' % ('NONE' if not multi_s_loops else 'FOUND'))
    P('  an entry changed after its `+compile-scc-in` returned:             %s' % (
        'NONE' if not (kinds['NARY-AFTER-RETURN'] or kinds['SURE-AFTER-RETURN'] or kinds['CHANGED-AFTER-RETURN']
                       or kinds['SNAPSHOT-FINAL']) else 'FOUND'))
    P('  a read of an OUTSIDE callee, or any read at `%done` or in a whole-subject run,')
    P('  that is not the final entry:                                       %s' % ('NONE' if not out_bad else 'FOUND (%d)' % len(out_bad)))
    P('  findings in all: %d' % len(bad))
    if verbose or bad:
        for x in bad[:200 if verbose else 40]:
            P('  FINDING %s case %s bell %s: %s' % x)
    if verbose or out_bad:
        for x in out_bad[:200 if verbose else 40]:
            P('  READ %s: case %s, compile of %s, callee %s read %s, final %s' % x)


if __name__ == '__main__':
    if len(sys.argv) < 3:
        print(__doc__)
    elif sys.argv[1] == '--sum':
        summ(sys.argv[2], '-v' in sys.argv)
    else:
        src = open(sys.argv[1]).read()
        for anchor, prt, where in PATCHES:
            assert src.count(anchor) == 1, (anchor, src.count(anchor))
            src = src.replace(anchor, {'b': prt + anchor, 'a': anchor + prt, 'r': prt}[where])
        open(sys.argv[2], 'w').write(src)
        ck = open(sys.argv[3]).read()
        assert ck.count(E_ANCHOR) == 1
        open(sys.argv[4], 'w').write(ck.replace(E_ANCHOR, E_PRINT + E_ANCHOR))
