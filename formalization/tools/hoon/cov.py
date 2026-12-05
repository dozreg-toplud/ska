#!/usr/bin/env python3
"""cov.py (track X8, 2026-12-04, TEST ONLY; tally `cov.txt`): COVERAGE of the four classes inside
which the pill links of the gate are theorems, at every pair the compiler opens on a corpus.

  OneStat     (`lemmas/Compiler/CompSccOfSoftCall.lean`) at every `%done` compile of `member` of a
              bell alone in its SCC that does not call itself (K's one-bell run; `h := ht b`,
              `S := [b ~ ~]`, `st := St.empty`)
  MemDoneStat (`lemmas/Glue/SccNestCallee.lean`) at every `%done` compile of a member of a swept
              SCC; its only static conjunct is `OneStat` at the SCC `S`, callee below OR A MEMBER
  SweepStat   (same file) at every `%may` / `%must` compile of a member
  OneTabCls   (`lemmas/Glue/OneStatTab.lean`; `OneCls` of `Glue/GateTableLeaves.lean` is it at
              every nomm of `+inlined`) at every pair (gate `+compile-unary`, one-bell bell of
              `sccs.cache`), the pairs of `gatetab.py`

Usage (from formalization/tools/hoon; OUT any directory, B the library):
  regcorpus.py --driver OUT/ck.hoon; regcorpus.py B OUT/l1.hoon
  regone.py OUT/l1.hoon OUT/l2.hoon OUT/ck.hoon OUT/ck-all.hoon --members
  sweepcls.py OUT/l2.hoon OUT/l3.hoon; loopleaf.py OUT/l3.hoon OUT/lib.hoon
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/ck-all.hoon 3400 > OUT/all.out
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoon.sh loopscc.hoon 900 > OUT/scc.out   (and loopmem.hoon)
  gatetab.py --kept B OUT/g1.hoon; cov.py --gatelib OUT/g1.hoon OUT/g2.hoon
  regport.py --plain OUT/g --set all --lib OUT/g2.hoon
  heavy.sh 4G env RUNHOON_LIB=OUT/g/lib.hoon runhoonreg.sh OUT/g/test.hoon 3400 > OUT/gate.out
  cov.py --sum NAME=OUT/all.out[:-u|:+u|:=regsmall] ..   the three member-side classes (`:=regsmall`:
                                               the cases of regsmall, the prefix of `all`)
  cov.py --gate NAME=OUT/gate.out ..           OneTabCls
  cov.py --show NAME=OUT/all.out S B           one compile
  cov.py --gatelib IN.hoon OUT.hoon            one more print at the gate of gatetab.py:
      [%x8g func c rin skel]  per one-bell row (`%one` / `%oops`): the skeleton (regone.py's walk,
      `S := [c ~ ~]`) of the nomm `+inlined` returns for `c` at the gate's cache

TRACK K53: `OneStat` AND `OneTabCls` ARE ONE CLASS EACH, the soft class (the Lean definitions lost
their first disjunct; the hinted class is inside as a theorem, `Compiler.oneStat_of_hinted`,
`Glue.oneTabCls_of_hinted`), and the need the soft class asks at a direct call is the one the call
reads (`memoNeed`: nothing at a CELL memo key).  So a pair is OUTSIDE when an evaluated conjunct of
the soft class fails.  The hinted class is still evaluated and counted as a sub-count ("hinted"),
and a pair in the hinted class and outside the soft one is printed as a DISAGREEMENT (the theorem
says there is none).

A pair is OUTSIDE a class when an evaluated conjunct of it fails.  The FIRST failing
conjunct of the class and of the hinted sub-class is reported, in the order of the Lean definition (HintAll's two
predicates are one conjunct; the calls of a compile are not matched to its nodes, so a failure
inside HintAll is named by its kind).  The conjuncts and how each is evaluated: section 0 of
`cov.txt` (static from the skeleton; per call from the prints of `regone.py` (`%x4c`, `%x4d`, the
`nary.cache` / `sure.cache` table `%x4e` after the case), `sweepcls.py` (`%i19s`), `loopleaf.py`
(`%i25s`, `%i25d`), `gatetab.py` (`%n6r`, `%n6s`)).
"""
import os, re, sys, resource
from collections import Counter, defaultdict

resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))
sys.setrecursionlimit(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regcorpus as RC  # noqa: E402
import regone as R1     # noqa: E402

Y = lambda v: v == 0
TAGS = ('case', 'x4m', 'x4l', 'x4c', 'x4d', 'x4e', 'i25e', 'i25x', 'i25s', 'i25d', 'i19s', 'x8g')
MODES = {RC.atom(t): t for t in ('may', 'must', 'done')}
NE = 'not evaluated'
# Track K54: a callee the pill NEVER COMPILED (no `nary.cache` entry after the case).  The pill reads
# no need there: the call is DROPPED (the test of the drop stands before `+callee-need`, Hoon line
# 3964) or is at a CELL memo key (`[this+~ gen]`, line 3985).  The Lean classes ask there `D c`, which
# is the domain of the SCC table (`InSc sc`: a theorem, `calleeLow_tab`), and a need of the MODEL's
# table (`SoftCallStat` off a cell key; `SweepStat.run` at every key until track K55, off a cell key
# since: `memoNeed`, as `SoftCallStat`): the model's totality (M2) at a
# bell the pill did not reach, which the pill's table cannot evaluate.  The twin read both as "an
# entry of `nary.cache`" and counted such pairs OUTSIDE (new sets: 4 + 3 + 9 pairs, 7 calls, 5 callees).
UNREACHED = ('M2 at an UNREACHED callee: a need of the model\'s table at a callee the pill never compiled '
             '(dropped call or cell memo key)')

# ---------------------------------------------------------------- the gate library
N6R = '    ~&  [%n6r (mug func) (mug c) row (~(has by nary.cache) c) =(c func)]\n'
X8G = '''    ~?  ?=(?(%one %oops) -.row)
      ^-  *
      :*  %x8g  (mug func)  (mug c)
          (~(get by call.cole.jets.long-ska) c)
          %:  x8-skel
            -:(inlined c long-ska jets-hot cache)
            (~(put in *(set bell)) c)
            code.long-ska
            call.cole.jets.long-ska
            nary.cache
          ==
      ==
'''


def gatelib(src):
    assert src.count(N6R) == 1 and src.count(RC.A_WALK) == 1
    return src.replace(RC.A_WALK, R1.WALK.replace('x4-skel', 'x8-skel') + RC.A_WALK).replace(N6R, N6R + X8G)


# ---------------------------------------------------------------- OneStat, conjunct by conjunct
def onestat(nm, dyn, drop, member, ends):
    """(inside?, first failing conjunct of the hinted class, of `OneStat` (the soft class), not-evaluated
    conjuncts).  `member(c)`: the callee is in the SCC `S`; `ends`: an end table was printed.
    Track K53: inside is "the soft class holds" (the definition is that class; the hinted class is
    inside it by `oneStat_of_hinted`, and is evaluated for the sub-count and the cross-check)."""
    ns = R1.nodes(nm)
    calls = [x for x in ns if x[0] == 'n2' and x[3] is not None]
    means = [x for x in ns if x[0] == 'mean']
    ne = set()

    read = {d['c'] for d in dyn if d['key'] != 2}      # the callees whose need the compile READ

    def below_ok(c, d_end, ned_sur, cell=False):
        # OneCallOk's first case: `D c` (an entry of the table) and the need / sure need read are
        # the table's; its second case: `c` a member (the reads are the loop state's by definition)
        if member(c):
            return None
        if not ends:
            ne.add('OneCallOk: D c / envb reads env (no table printed)')
            return None
        if d_end is None:
            if cell:        # nothing is asked of the need at a cell key, and `D c` is a theorem
                return None
            if c not in read:
                ne.add(UNREACHED)
                return None
            return 'OneCallOk: D c (no table entry of the callee after the case, and the compile READ its need)'
        if ned_sur is not None and d_end != ned_sur:
            return 'OneCallOk: envb.need / envb.sure at c are not the table\'s'
        return None

    def one_call_ok():
        for x in calls:
            if not x[3][1]['code']:
                return 'OneCallOk: CodePure (callee with no code entry)'
        for d in dyn:
            if d['hot']:
                return 'OneCallOk: a ring with a hot driver'
            r = below_ok(d['c'], d['end'], (d['ned'], d['sur']) if d['key'] != 2 else None, d['key'] == 2)
            if r:
                return r
        for d in drop:
            r = below_ok(d['c'], d['end'], None, d['key'] == 2)
            if r:
                return r
        return None

    def need_at(c, end, cell=False):
        if member(c):
            return True
        if not ends:
            ne.add('a need at the callee (no table printed)')
            return True
        if end is None and cell:        # the hinted class asks no need at a cell key either (`hintKeyBells`)
            return True
        if end is None and c not in read:
            ne.add(UNREACHED)
            return True
        return end is not None

    keyed_ends = {}
    for d in dyn + drop:
        keyed_ends.setdefault(d['c'], d['end'])

    def sof_all(v):
        # v None (track K38, the soft disjunct): no VALUE is asked, only that the test returns
        for d in dyn:
            if v is not None and d['key'] == 0 and d['sof'] != v:
                return 'HintAll: SofAtTest %s (a keyless compiled call with `sof` %s)' % (
                    'false' if not v else 'true', '&' if d['sof'] else '|')
        for d in drop:
            if d['key'] != 0:
                continue
            if d['test'] in (2, 4):
                ne.add('SofAtTest at a DROPPED call whose test has no table need (member callee)')
                continue
            if d['test'] == 3:
                return 'HintAll: SofAtTest (the test at a dropped call crashes)'
            if v is not None and (d['test'] == 0) != v:
                return 'HintAll: SofAtTest %s (a dropped call whose test is %s)' % (
                    'false' if not v else 'true', '&' if d['test'] == 0 else '|')
        return None

    # the hinted disjunct
    d1 = None
    if not R1.hint_ok_m(nm):
        d1 = 'HintOkM'
    if d1 is None:
        d1 = one_call_ok()
    if d1 is None:
        for x in calls:
            if x[3][0] != 0 and not need_at(x[3][1]['c'], keyed_ends.get(x[3][1]['c']), x[3][0] == 2):
                d1 = 'hintKeyBells: a need at a memo-keyed callee'
                break
    if d1 is None:
        for x in means:
            if x[3] and not x[4]['code']:
                d1 = 'meanBells: CodePure of a constant trap'
                break
    if d1 is None:
        d1 = sof_all(False)
        if d1 is None:
            for x in means:
                if not (x[3] and x[4]['pure']):
                    d1 = 'HintAll: meanKonst (a `%mean` with no constant)'
                    break
    # the soft disjunct
    d2 = None
    if not R1.soft_form(True, True, nm):
        d2 = 'softForm true true'
    if d2 is None:      # track K44: the soft disjunct asks of a `%mean` what the hinted one asks
        for x in means:
            if x[3] and not x[4]['code']:
                d2 = 'meanBells: CodePure of a constant trap'
                break
    if d2 is None:
        d2 = one_call_ok()
    # track K52: `SoftCallStat` asks nothing of the purity of a callee any more (K50's last conjunct is gone:
    # the dropped call is linked at any `p`, `q`)
    # track K53: the need is `memoNeed k (envb.need c)`: nothing is asked at a CELL memo key (key 2)
    if d2 is None:
        for d in dyn + drop:
            if d['key'] == 2:
                continue
            if not need_at(d['c'], d['end']):
                d2 = 'SoftCallStat: a need at the callee'
                break
    if d2 is None:
        d2 = sof_all(None)      # track K38: `SoftCallStat` asks `SofIsTest`, no value (it asked `&`)
    if d2 is None:
        # track K44: `M` was `meanKonst .. isSome`; track K46: `M` is "a constant, OR `OneCallOk` at the
        # trap's bell and a need".  Of the second disjunct the skeleton gives the code entry; the hot
        # driver of a ringed trap and the table entry of the trap (`D c`, the need) are printed only
        # where the trap is also a direct callee of the nomm, and are NOT EVALUATED elsewhere.
        for x in means:
            if x[3] and x[4]['pure']:
                continue
            f = x[4]
            if not f['code']:
                d2 = 'M: OneCallOk at the trap of a `%mean` with no constant (no code entry)'
                break
            if f['ring']:
                ne.add('M: no hot driver at a RINGED trap of a `%mean` with no constant (not printed)')
            if member(f['c']):
                continue
            if f['c'] in keyed_ends:
                r = below_ok(f['c'], keyed_ends[f['c']], None)
                if r:
                    d2 = 'M at the trap: ' + r
                    break
            else:
                ne.add('M: `D c` and a need at the trap of a `%mean` with no constant (its table entry is not printed)')
    return (d2 is None), d1, d2, ne


# ---------------------------------------------------------------- reading a run of the member side
def load(path):
    flt = None
    m = re.match(r'(.*):([+=-])(\w+)$', path)
    if m:
        path, flt = m.group(1), (m.group(2), m.group(3))
    for t in TAGS:
        RC.TAGS[RC.dots(RC.atom(t))] = t
    ev, twice = RC.events(path)
    case = None; stack = []; frames = 0
    cur = {}; comps = []; sweeps = []; pend = []; ends = False; sccs = {}
    for tag, n in ev:
        if tag == 'case':
            case = RC.cord(n) if isinstance(n, int) else RC.cord(n[0]); continue
        if tag == 'i25e':
            S, hit, mem = RC.tup(n, 3)
            frames += 1
            stack.append((S, set(RC.lst(mem)), Y(hit), frames))
            if not Y(hit):
                sccs[frames] = dict(case=case, S=S, members=set(RC.lst(mem)), nested=len(stack) > 1)
            continue
        if tag == 'i25x':
            assert stack and stack[-1][0] == n
            stack.pop(); continue
        P = set().union(*[f[1] for f in stack[:-1]]) if len(stack) > 1 else set()
        if tag in ('x4m', 'x4l'):
            s, (b, (rin, sk)) = n
            assert stack and stack[-1][0] == s and b in stack[-1][1], (case, tag)
            c = dict(kind='one' if tag == 'x4m' else 'mem', case=case, s=s, b=b, rin=rin, nm=R1.dec(sk), dyn=[],
                     drop=[], frame=stack[-1][3], nmem=len(stack[-1][1]), P=P, done=None)
            cur[(s, b)] = c; comps.append(c)
        elif tag == 'x4c':
            v = RC.tup(n, 11)
            d = dict(c=v[2], key=v[3], sof=Y(v[4]), tail=Y(v[5]), ring=Y(v[6]), hot=Y(v[7]), ned=v[8], sur=v[9],
                     form=Y(v[10]), end=None)
            if (v[0], v[1]) in cur:
                cur[(v[0], v[1])]['dyn'].append(d); pend.append(d)
        elif tag == 'x4d':
            v = RC.tup(n, 5)
            d = dict(c=v[2], key=v[3], test=v[4], end=None)
            if (v[0], v[1]) in cur:
                cur[(v[0], v[1])]['drop'].append(d); pend.append(d)
        elif tag == 'x4e':
            ends = True
            tab = {e[0]: (e[1][0], e[1][1]) for e in RC.lst(n[1])}
            for d in pend:
                d['end'] = tab.get(d['c'])
            pend = []
        elif tag == 'i25s':
            S, b, mode, inl, ikeep, outk, outs = RC.tup(n, 7)
            assert stack[-1][0] == S and b in stack[-1][1]
            sweeps.append(dict(case=case, s=S, b=b, mode=MODES[mode], inl=Y(inl), ikeep=Y(ikeep),
                               outs=RC.lst(outs), P=P, frame=stack[-1][3], nmem=len(stack[-1][1]), cls=None,
                               outn=None))
        elif tag == 'i19s':
            S, b, mode, nodes, rows = RC.tup(n, 5)
            w = sweeps[-1]
            assert (w['s'], w['b'], w['mode']) == (S, b, MODES[mode]) and w['cls'] is None
            w['cls'] = {RC.cord(t): (tot, fal) for t, tot, fal in (RC.tup(r, 3) for r in RC.lst(rows))}
            w['size'] = nodes
        elif tag == 'i25d':
            f = RC.tup(n, 18)
            S, b = f[0], f[1]
            outn = Y(f[13])
            for w in sweeps:
                if w['frame'] == stack[-1][3] and w['b'] == b and w['outn'] is None:
                    w['outn'] = outn; w['doneouts'] = set(RC.lst(f[17]))
            if (S, b) in cur:
                cur[(S, b)]['done'] = dict(outn=outn, inl=Y(f[3]))
    assert not stack
    keep = lambda c: flt is None or (
        (c['case'] in ('boot',) + tuple(RC.DEFAULT[:20])) if flt == ('=', 'regsmall') else
        (c['case'] is not None and (c['case'].startswith(flt[1]) == (flt[0] == '+'))))
    return [c for c in comps if keep(c)], [w for w in sweeps if keep(w)], ends, twice, \
        {k: v for k, v in sccs.items() if keep(v)}


def sweepstat(w):
    """(first failing conjunct of `SweepStat.run` or None, not-evaluated set)."""
    ne = set()
    if not w['inl']:
        return 'run: inl b = some nm (the nomm is not the cold `+inlined`)', ne
    c = w['cls']
    for t, nm in (('ax6', 'RsClsF: %6 NoAx0 of the branches'), ('sf6', 'RsClsF: %6 SfClosed of the branches'),
                  ('sf11', 'RsClsF: %11 SfClosed of q'), ('sfm', 'RsClsF: %mean SfClosed of p, q'),
                  ('mp', 'RsClsF: %mean MeanPure')):
        if c.get(t, (0, 0))[1]:
            return nm, ne
    if c.get('cc', (0, 0))[1]:
        return 'CallCode / RsClsF: CodePure at a direct callee', ne
    if any(o in w['P'] for o in w['outs']):
        return 'ShapeOKQT: a callee outside S in progress', ne
    if w['outn'] is None:
        ne.add('ShapeOKQT: a need at an outside callee (no %done run of the member followed)')
    elif not w['outn'] or not set(w['outs']) <= w['doneouts']:
        # track K54: an outside callee with no entry at the end of the `%done` run was compiled in no
        # pass, so no pass read its need.  Track K55: the class asks no need at a CELL memo key any
        # more; this print has no key per sweep callee, so the note is still put at such a pair (the
        # twin is coarser than the class there: the pair is INSIDE either way, and no count moves)
        ne.add(UNREACHED)
    if c.get('jet', (0, 0))[1]:
        return 'ShapeOKQT: xs.jet c = false', ne
    if c.get('soft', (0, 0))[1]:
        return 'ShapeOKQT: SfClosed (made p sup) at a keyless call', ne
    if c.get('void', (0, 0))[1]:
        return 'ShapeOKQT: c.less /= %void', ne
    return None, ne


def ringtxt(c):
    return ' (ringed bell)' if c.get('rin') not in (0, None) else ''


def summ(args):
    P = print
    for a in args:
        name, path = a.split('=', 1)
        comps, sweeps, ends, twice, sccs = load(path)
        P()
        P('== %s (%s)%s' % (name, path.split('/')[-1], ', two equal evaluations, the first kept' if twice else ''))
        multi = {k: v for k, v in sccs.items() if len(v['members']) > 1}
        P('`+compile-scc-in` misses %d: one-member %d, MULTI-MEMBER %d (distinct SCCs %d, members per SCC %s)' % (
            len(sccs), len(sccs) - len(multi), len(multi), len({v['S'] for v in multi.values()}),
            dict(sorted(Counter(len(v['members']) for v in multi.values()).items()))))
        if multi:
            P('  multi-member SCCs by case: %s' % ' '.join('%s %d' % kv for kv in Counter(
                v['case'] for v in multi.values()).items()))
        for kind, cname in (('one', 'OneStat (one-bell %done compile)'), ('mem', 'MemDoneStat (member %done compile)')):
            cs = [c for c in comps if c['kind'] == kind]
            res = []
            for c in cs:
                memb = {x[3][1]['c'] for x in R1.nodes(c['nm']) if x[0] == 'n2' and x[3] is not None and x[3][1]['ins']}
                ins, d1, d2, ne = onestat(c['nm'], c['dyn'], c['drop'], lambda m: m in memb, ends)
                c['ins'], c['d1'], c['d2'], c['ne'] = ins, d1, d2, ne
                c['size'] = len(R1.nodes(c['nm']))
                res.append(c)
            out = [c for c in res if not c['ins']]
            P('%s: pairs %d, inside %d (hinted %d, soft only %d), OUTSIDE %d' % (
                cname, len(res), len(res) - len(out), sum(1 for c in res if c['d1'] is None and c['d2'] is None),
                sum(1 for c in res if c['d1'] is not None and c['d2'] is None), len(out)))
            bad = [c for c in res if c['d1'] is None and c['d2'] is not None]
            if bad:     # track K53: `oneStat_of_hinted` says the hinted class is inside the soft one
                P('  DISAGREEMENT with `oneStat_of_hinted`: %d pairs in the hinted class and outside the soft one (%s)' % (
                    len(bad), bad[0]['d2']))
            if kind == 'mem':
                mm = [c for c in res if c['nmem'] > 1]
                P('  at members of MULTI-MEMBER SCCs: pairs %d, inside %d, outside %d; calls to a member %d (sof & %d)' % (
                    len(mm), sum(1 for c in mm if c['ins']), sum(1 for c in mm if not c['ins']),
                    sum(1 for c in mm for x in R1.nodes(c['nm']) if x[0] == 'n2' and x[3] and x[3][1]['ins']),
                    sum(1 for c in mm for d in c['dyn'] if d['sof'] and any(
                        x[0] == 'n2' and x[3] and x[3][1]['ins'] and x[3][1]['c'] == d['c'] for x in R1.nodes(c['nm'])))))
            if kind == 'mem':
                # track K54 (F.2): `SofIsTest` at a member's keyless call to a MEMBER.  The pill tests `sof` at the
                # sure need it READS at the call (`b-sur`, the print `%x4c`); the model fact is that this is the
                # callee's FINAL `sure.cache` entry (the table `%x4e` after the case): the final pass leaves the
                # sweeps' entries as they are (line 3556, `?:  done  u.was`)
                mc = [(c, d) for c in res for d in c['dyn'] if d['key'] == 0 and any(
                    x[0] == 'n2' and x[3] and x[3][1]['ins'] and x[3][1]['c'] == d['c'] for x in R1.nodes(c['nm']))]
                noend = [(c, d) for c, d in mc if d['end'] is None]
                bad = [(c, d) for c, d in mc if d['end'] is not None and d['end'][1] != d['sur']]
                P('  F.2, keyless compiled calls of a member to a MEMBER: %d (sof & %d; in %d compiles); the sure need '
                  'read is the final `sure.cache` entry at %d, DIFFERENT at %d, no end entry at %d' % (
                      len(mc), sum(1 for c, d in mc if d['sof']), len({(c['s'], c['b'], c['frame']) for c, d in mc}),
                      len(mc) - len(bad) - len(noend), len(bad), len(noend)))
                for c, d in bad[:5]:
                    P('    DISAGREEMENT (F.2): case %s, S %d, bell %d, callee %d, sof %s, the need read %s the final one' % (
                        c['case'], c['s'], c['b'], d['c'], '&' if d['sof'] else '|',
                        'IS' if d['end'][0] == d['ned'] else 'IS NOT'))
            grp = defaultdict(list)
            for c in out:
                grp[(c['d1'], c['d2'])].append(c)
            for (d1, d2), g in sorted(grp.items(), key=lambda kv: -len(kv[1])):
                m = min(g, key=lambda c: c['size'])
                P('  %4d  hinted: %s | soft: %s' % (len(g), d1, d2))
                P('        smallest: case %s, S %d, bell %d%s, %d nodes, %d members; by case %s' % (
                    m['case'], m['s'], m['b'], ringtxt(m), m['size'], m['nmem'],
                    ' '.join('%s %d' % kv for kv in Counter(c['case'] for c in g).items())))
                why = Counter()
                for c in g:
                    r = set(); R1.soft_why(True, c['nm'], r); why[' + '.join(sorted(r))] += 1
                P('        softForm fails by (sets): %s' % '; '.join('%d %s' % (k, w) for w, k in why.most_common(4)))
                sc = [(c, d) for c in g for d in c['dyn'] if d['sof']]
                if sc:
                    memb = lambda c: {x[3][1]['c'] for x in R1.nodes(c['nm']) if x[0] == 'n2' and x[3] and x[3][1]['ins']}
                    P('        their `sof` & calls %d: to a member %d, tail goal %d, ringed callee %d; compiles with one '
                      'soft call and no other call %d' % (
                          len(sc), sum(1 for c, d in sc if d['c'] in memb(c)), sum(1 for c, d in sc if d['tail']),
                          sum(1 for c, d in sc if d['ring']),
                          sum(1 for c in g if len(c['dyn']) + len(c['drop']) == 1 and c['dyn'] and c['dyn'][0]['sof'])))
            nes = Counter(x for c in res for x in c['ne'])
            for x, k in nes.items():
                P('  NOT EVALUATED at %d pairs: %s' % (k, x))
        res = []
        for w in sweeps:
            f, ne = sweepstat(w)
            w['f'], w['ne'] = f, ne
            res.append(w)
        out = [w for w in res if w['f']]
        P('SweepStat (member %%may / %%must compile): pairs %d (may %d, must %d; bells in progress at %d), inside %d, '
          'OUTSIDE %d' % (len(res), sum(1 for w in res if w['mode'] == 'may'), sum(1 for w in res if w['mode'] == 'must'),
                          sum(1 for w in res if w['P']), len(res) - len(out), len(out)))
        mm = [w for w in res if w['nmem'] > 1]
        P('  at members of MULTI-MEMBER SCCs: pairs %d, inside %d, outside %d' % (
            len(mm), sum(1 for w in mm if not w['f']), sum(1 for w in mm if w['f'])))
        grp = defaultdict(list)
        for w in out:
            grp[w['f']].append(w)
        for f, g in sorted(grp.items(), key=lambda kv: -len(kv[1])):
            m = min(g, key=lambda w: w.get('size', 0))
            P('  %4d  %s; smallest: case %s, S %d, bell %d, %s nodes' % (len(g), f, m['case'], m['s'], m['b'], m.get('size')))
        nes = Counter(x for w in res for x in w['ne'])
        for x, k in nes.items():
            P('  NOT EVALUATED at %d pairs: %s' % (k, x))
        if multi:
            P('  the multi-member SCCs, one line each: case, S, members, MemDoneStat in/out at its %done pairs, '
              'SweepStat in/out at its sweep pairs')
            for k, v in sorted(multi.items(), key=lambda kv: len(kv[1]['members'])):
                cm = [c for c in comps if c['kind'] == 'mem' and c['frame'] == k]
                wm = [w for w in sweeps if w['frame'] == k]
                P('    %-5s S %-11d members %3d  MemDoneStat %3d/%-3d  SweepStat %3d/%-3d' % (
                    v['case'], v['S'], len(v['members']), sum(1 for c in cm if c['ins']),
                    sum(1 for c in cm if not c['ins']), sum(1 for w in wm if not w['f']), sum(1 for w in wm if w['f'])))
        unmatched = sum(1 for w in res if w['cls'] is None)
        if unmatched:
            P('  (%d sweep pairs without a sweepcls.py record)' % unmatched)


# ---------------------------------------------------------------- the gate: OneTabCls
def gate(args):
    P = print
    num = lambda x: int(x.replace('.', ''))
    flag = lambda x: x == '%.y'
    for t in TAGS:
        RC.TAGS[RC.dots(RC.atom(t))] = t
    for a in args:
        name, path = a.split('=', 1)
        rows = []; sofs = defaultdict(list); first = None; case = 'boot'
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
                rows.append(dict(case=case, func=key[0], c=key[1], kind=m.group(3), hint=flag(m.group(5)), soft=flag(m.group(4)),
                                 dir=num(m.group(6)), key=num(m.group(7))))
                continue
            m = re.match(r'\s*\[%n6s (\S+) (\S+) (\S+)\]\s*$', line)
            if m:
                sofs[num(m.group(1))].append((flag(m.group(2)), flag(m.group(3))))
        ev, twice = RC.events(path)
        sk = [n for t, n in ev if t == 'x8g']
        ones = [r for r in rows if r['kind'] in ('one', 'oops')]
        assert len(sk) >= len(ones), (len(sk), len(ones))
        for r, n in zip(ones, sk):
            f, (c, (rin, s)) = n
            assert (f, c) == (r['func'], r['c']), ((f, c), (r['func'], r['c']))
            r['nm'] = R1.dec(s); r['rin'] = rin
        res = Counter(); grp = defaultdict(list); ne = Counter()
        for r in ones:
            nm = r['nm']; ns = R1.nodes(nm)
            calls = [x for x in ns if x[0] == 'n2' and x[3] is not None]
            means = [x for x in ns if x[0] == 'mean']
            seen = [s for (nokey, s) in sofs.get(r['c'], []) if nokey]
            nokeycalls = [x for x in calls if x[3][0] == 0]
            if r['kind'] == 'oops':
                ne['the forced compile crashed (no test pushed)'] += 1
            if nokeycalls and not seen:
                ne['the table\'s `sof` (the bell was compiled nowhere at `mono` `|`)'] += 1
            keyed = [x for x in calls if x[3][0] != 0]
            if keyed:
                ne['a table need at a memo-keyed callee (`hintKeyBells`)'] += 1
            # the hinted class (track K53: a sub-class, `oneTabCls_of_hinted`; the class is `d2`)
            d1 = None
            if not R1.hint_ok_m(nm):
                d1 = 'HintOkM'
            elif any(seen):
                d1 = 'HintAll: the table\'s sof = false at a keyless call (a print `&`)'
            else:
                for x in means:
                    if not (x[3] and x[4]['pure']):
                        d1 = 'HintAll: meanKonst (a `%mean` with no constant)'
                        break
            d2 = None
            if not R1.soft_form(True, True, nm):
                d2 = 'softForm true true'
            else:
                # track K46: `M` is "a constant, OR a need of the table at the trap's bell" (K44: a constant)
                if not all(x[3] and x[4]['pure'] for x in means):
                    ne['a table need at the trap of a `%mean` with no constant (the soft class)'] += 1
                if calls:     # track K38: no value of the table's `sof` is asked in the soft disjunct
                    ne['a table need at a callee of the soft class'] += 1
            r['d1'], r['d2'] = d1, d2
            r['size'] = len(ns)
            # track K53: inside is the soft class; "IN hinted" counts its pairs in the hinted sub-class
            if d2 is None and d1 is None:
                res['IN hinted'] += 1
            elif d2 is None:
                res['IN soft'] += 1
            else:
                res['OUT'] += 1
                grp[(d1, d2)].append(r)
                if d1 is None:
                    ne['DISAGREEMENT with `oneTabCls_of_hinted`: in the hinted class and outside the soft one'] += 1
            # track K37: `gatetab.py --kept`'s `hint` tests `meanKonst` at every `%mean` too
            # track K44: its `soft` tested it too; track K46: `soft` is the shape alone again (the soft
            # disjunct's `M` is "a constant or a table need at the trap", whose second half no print has)
            if (r['soft'] != R1.soft_form(True, True, nm)) or (
                    r['hint'] != (R1.hint_ok_m(nm) and all(x[3] and x[4]['pure'] for x in means))):
                ne['DISAGREEMENT of gatetab.py\'s shape bits with the skeleton'] += 1
        P()
        P('== %s (%s)%s' % (name, path.split('/')[-1], ', two equal evaluations, the first kept' if twice else ''))
        P('OneTabCls: pairs (gate, one-bell bell) %d (distinct bells %d, gates %d), loop pairs %d; IN hinted %d, '
          'IN soft %d, OUTSIDE %d (gatetab.py --kept would say OUT %d)' % (
              len(ones), len({r['c'] for r in ones}), len({r['func'] for r in rows}),
              sum(1 for r in rows if r['kind'] == 'loop'), res['IN hinted'], res['IN soft'], res['OUT'],
              sum(1 for r in ones if r['kind'] == 'one' and not r['soft'])))
        for (d1, d2), g in sorted(grp.items(), key=lambda kv: -len(kv[1])):
            m = min(g, key=lambda r: r['size'])
            P('  %4d  hinted: %s | soft: %s' % (len(g), d1, d2))
            P('        bells %d; by case %s' % (len({r['c'] for r in g}), ' '.join(
                '%s %d' % kv for kv in Counter(r['case'] for r in g).items())))
            P('        smallest: case %s, bell %d (gate %d), %d nodes, %d `%%mean` (constant %d)' % (
                m['case'], m['c'], m['func'], m['size'],
                sum(1 for x in R1.nodes(m['nm']) if x[0] == 'mean'),
                sum(1 for x in R1.nodes(m['nm']) if x[0] == 'mean' and x[3] and x[4]['pure'])))
        for x, k in ne.items():
            P('  NOT EVALUATED / note at %d pairs: %s' % (k, x))
        small = [r for r in ones if r['case'] in ('boot',) + tuple(RC.DEFAULT[:20])]
        P('  the prefix boot + regsmall (the first 20 cases, the same states): pairs %d, OUTSIDE %d' % (
            len(small), sum(1 for r in small if r['d1'] is not None and r['d2'] is not None)))


if __name__ == '__main__':
    if sys.argv[1] == '--gatelib':
        open(sys.argv[3], 'w').write(gatelib(open(sys.argv[2]).read()))
    elif sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    elif sys.argv[1] == '--gate':
        gate(sys.argv[2:])
    elif sys.argv[1] == '--show':
        name, path = sys.argv[2].split('=', 1)
        comps, sweeps, ends, twice, sccs = load(path)
        for c in comps:
            if c['s'] == int(sys.argv[3]) and c['b'] == int(sys.argv[4]):
                print(c['case'], c['kind'], 'members', c['nmem'])
                print(R1.show(c['nm']))
                for d in c['dyn'] + c['drop']:
                    print(d)
    else:
        print(__doc__)
