#!/usr/bin/env python3
"""loopleaf.py (track I25, 2026-12-04, TEST ONLY; tally `loopleaf.txt`).

  loopleaf.py IN.hoon OUT.hoon        an instrumented copy of the library IN.hoon
  loopleaf.py --sum NAME=out.txt ..   the tally of runs

THE THREE PILL-SIDE STATEMENTS OF THE LOOP, EXECUTED AS `LoopOwn` STATES THEM
(`lemmas/Glue/SccFinalOf.lean`; the record `NestLoopLeaves.own` of `Glue/SccNestCallee.lean`):
`sweepMay`, `sweepMust` at their static part (`SweepLeftT .. (fun _ => False)`,
`lemmas/Compiler/CompRunShapeSweepT.lean`) and `doneCall` (`MemDoneCallS2`,
`lemmas/Compiler/CompSccLoopSoftMemDone2.lean`), at EVERY call of `member` inside
`+compile-scc-in`, with the bells in progress read off the nesting of the prints.

Prints (raw nouns, bells as mugs):
  [%i25e S hit members]   `+compile-scc-in` entered on the SCC `S`; `hit`: every member in `nary`
  [%i25x S]               it returned
  [%i25s S b mode inl ikeep outk outs]   in `member`, after `+inlined`, mode `%may` / `%must`
  [%i25d S b keep inl miss sccs mono iold inew closed next sext nsure outn newn sx kmiss outs]
                                         in `member`, mode `%done`, after the run (`cache.gen`)

What each field says, and the conjunct of the Lean statement it executes (`CACHE` is the cache
`member` is called with, `CA1` the cache `+inlined` returns, `C` the cache after the run):
  inl     the nomm `+inlined` returns for `b` is the one it returns from an EMPTY `inl.cache`
          (`nock .. inlBody = some (C nm.toNoun CA1)` with `nm` of `r.info b`, the same at every
          call: the model `inl` of `InlKeep` / `InlEnt` is `+inlined` at the key, cold)
  ikeep   (sweeps) `InlKeep inl CACHE CA1`: `nary`, `mono`, `sccs`, `sure` of `CA1` are those of
          `CACHE`, every old `inl` entry is kept, every new one is the cold `+inlined` of its key
  outs    the direct callees and `%mean` bells of the nomm outside the SCC.  `SweepCallee` /
          `MeanLeftT.callee`: not in progress (`¬ P`: here, no member of an SCC whose
          `+compile-scc-in` is open below this one), and `env.need` has it: `outn` of the
          `%done` call of the same member (every one whose need the compiler READS has a `nary`
          entry in `C`: every direct callee, and a `%mean` bell with no constant trap)
  outk    the `%mean` bells among `outs` with a constant trap (`+mean-konst`: `k` a cell and the
          bell `pure`): `+run` and `+run-shape` read no need of them; `kmiss`: those with NO `nary`
          entry in `C`.  `MeanLeftT.callee` asks `∃ nb, env.need b = some nb` of them all the
          same, and its reader `meanNeedT_sweep` proves `MeanNeedT`, which asks nothing there
  miss    `QK`: no member of `S` has a `nary` entry in `C`
  sccs    `RK` (`RInl`): `sccs.cache` of `C` is that of `CACHE`
  mono    `RKD` at the kind `Noun` (`CacheDec`): `mono.cache` of `C` is that of `CACHE`
  iold    `RInl`: every `inl` entry of `CACHE` is kept in `C`
  inew    `InlEnt`: every new `inl` entry of `C` is the cold `+inlined` of its key
  closed  `NaryClosed`: every new `nary` key of `C` has an `sccs` entry all of whose members are
          in `nary` of `C`
  next    `Ext` (`CacheSub 2`): every `nary` pair of `CACHE` is a pair of `C`
  sext    `Ext` (`CacheSub 31`) and `SureHolds`: every `sure` pair of `CACHE` is a pair of `C` (the
          members' entries too: the run does not touch them)
  nsure   `AgreeIP`: every `nary` key of `C` has a `sure` entry
  newn    the new `nary` keys of `C`: none is in progress (`RKP`: the bells of `Pf` stay missing)
  sx      the `sure` keys of `C` with no `nary` entry: each is in progress (`AgreeIP`: a `sure`
          entry outside `P ∪ S` has a `nary` entry)
NOT executed here: the clauses `RsClsF`, `CallCode`, `jet`, `soft` of `SweepLeftT` (the print
`%i19s` of `sweepcls.py`, read by `--sum` when the library went through it first), the model's
answers (`lazeReal`, `runLCS2`, `shapeCol`, `needOrdAllocRegs`, `sureOf`, `finishLFCS2`: facts of
the models), `X` / `Y` of `CompRunAtXTS` (existential), and that an entry holds `env`'s need (the
writes: `regwrites.py`).

  python3 tools/hoon/sweepcls.py ../desk/lib/nock-compilation.hoon OUT/lib19.hoon
  python3 tools/hoon/loopleaf.py OUT/lib19.hoon OUT/lib25.hoon
  python3 tools/hoon/regport.py --plain OUT --set regsmall --lib OUT/lib25.hoon
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon tools/hoon/runhoonreg.sh OUT/test.hoon 1800 > OUT/reg.txt
  heavy.sh 4G env RUNHOON_LIB=OUT/lib25.hoon tools/hoon/runhoon.sh tools/hoon/loopscc.hoon 900 > OUT/scc.txt
  python3 tools/hoon/loopleaf.py --sum regsmall=OUT/reg.txt loopscc=OUT/scc.txt > tools/hoon/loopleaf.txt
"""
import os
import sys
from collections import Counter

sys.setrecursionlimit(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regcorpus as RC  # noqa: E402  (read only: the parser of the prints)

A_CSI = '''  ^-  [(map bell straight) cache=comp-cache]
  ?:  (levy ~(tap in scc) ~(has by nary.cache))
'''
P_CSI = '''  ^-  [(map bell straight) cache=comp-cache]
  =;  i25-res=[m=(map bell straight) cache=comp-cache]
    ~&  ^-(* [%i25x (mug scc)])
    i25-res
  ~&  ^-(* [%i25e (mug scc) (levy ~(tap in scc) ~(has by nary.cache)) (turn ~(tap in scc) mug)])
  ?:  (levy ~(tap in scc) ~(has by nary.cache))
'''
A_MEM = RC.A_MEM
B_MEM = '    =/  i25c=comp-cache  cache\n'
OUTS = '''      =/  outs2=(list [c=bell r=?])
        %+  skip
          =/  n  nomm
          |-  ^-  (list [c=bell r=?])
          ?-    n
              [^ *]      (weld $(n -.n) $(n +.n))
              [%0 *]     ~
              [%1 *]     ~
              [%2 *]
            =/  r  (weld $(n p.n) $(n q.n))
            ?~(info.n r [[b.u.info.n &] r])
          ::
              [%3 *]     $(n p.n)
              [%4 *]     $(n p.n)
              [%5 *]     (weld $(n p.n) $(n q.n))
              [%6 *]     :(weld $(n p.n) $(n q.n) $(n r.n))
              [%7 *]     (weld $(n p.n) $(n q.n))
              [%10 *]    (weld $(n q.p.n) $(n q.n))
              [%11 *]    ?@(p.n $(n q.n) (weld $(n q.p.n) $(n q.n)))
              [%12 *]    (weld $(n p.n) $(n q.n))
              [%mean *]
            :-  [b.n |(?=(~ k.n) !pure:(~(got by code.long-ska) b.n))]
            (weld $(n p.n) $(n q.n))
          ==
        |=([c=bell r=?] (~(has in scc) c))
      =/  outs=(list bell)  (turn outs2 |=([c=bell r=?] c))
      =/  outr=(list bell)  (turn (skim outs2 |=([c=bell r=?] r)) |=([c=bell r=?] c))
      =/  outk=(list bell)  (turn (skip outs2 |=([c=bell r=?] r)) |=([c=bell r=?] c))
'''
P_MEM = '''    ~?  !?=(%done mode)
      ^-  *
      =/  cold  -:(inlined b long-ska jets-hot i25c(inl ~))
      =/  ikeep=?
        ?&  =(nary.cache nary.i25c)
            =(mono.cache mono.i25c)
            =(sccs.cache sccs.i25c)
            =(sure.cache sure.i25c)
            (levy ~(tap by inl.i25c) |=([x=bell v=*] =(`*`[~ v] `*`(~(get by inl.cache) x))))
            %+  levy  ~(tap by inl.cache)
            |=  [x=bell v=*]
            ?:  (~(has by inl.i25c) x)  &
            =(v `*`-:(inlined x long-ska jets-hot i25c(inl ~)))
        ==
''' + OUTS + '''      [%i25s (mug scc) (mug b) mode =(`*`nomm `*`cold) ikeep (turn outk mug) (turn outs mug)]
'''
A_RUN = '''    =.  cache  cache.gen
    =/  was=(unit need-ordered)  (~(get by sure.cache) b)
'''
P_RUN = '''    =.  cache  cache.gen
    ~?  ?=(%done mode)
      ^-  *
      =/  cold  -:(inlined b long-ska jets-hot i25c(inl ~))
      =/  newn=(list bell)  (skip ~(tap in ~(key by nary.cache)) ~(has by nary.i25c))
      =/  newi=(list bell)  (skip ~(tap in ~(key by inl.cache)) ~(has by inl.i25c))
''' + OUTS + '''      :*  %i25d  (mug scc)  (mug b)  keep
          =(`*`nomm `*`cold)
          !(lien ~(tap in scc) ~(has by nary.cache))
          =(sccs.cache sccs.i25c)
          =(mono.cache mono.i25c)
          (levy ~(tap by inl.i25c) |=([x=bell v=*] =(`*`[~ v] `*`(~(get by inl.cache) x))))
          %+  levy  newi
          |=(x=bell =(`*`(~(got by inl.cache) x) `*`-:(inlined x long-ska jets-hot i25c(inl ~))))
          %+  levy  newn
          |=  x=bell
          =/  s  (~(get by sccs.cache) x)
          ?~  s  |
          (levy ~(tap in u.s) ~(has by nary.cache))
          (levy ~(tap by nary.i25c) |=([x=bell v=*] =(`*`[~ v] `*`(~(get by nary.cache) x))))
          (levy ~(tap by sure.i25c) |=([x=bell v=*] =(`*`[~ v] `*`(~(get by sure.cache) x))))
          (levy ~(tap in ~(key by nary.cache)) ~(has by sure.cache))
          (levy outr ~(has by nary.cache))
          (turn newn mug)
          (turn (skip ~(tap in ~(key by sure.cache)) ~(has by nary.cache)) mug)
          (turn (skip outk ~(has by nary.cache)) mug)
          (turn outs mug)
      ==
    =/  was=(unit need-ordered)  (~(get by sure.cache) b)
'''
PATCHES = [(A_CSI, P_CSI, 'r'), (A_MEM, B_MEM, 'b'), (A_MEM, P_MEM, 'a'), (A_RUN, P_RUN, 'r')]
NAMES = ('i25e', 'i25x', 'i25s', 'i25d', 'i19s', 'case')
MODES = {RC.atom(t): t for t in ('may', 'must', 'done')}
DFLD = ['inl', 'miss', 'sccs', 'mono', 'iold', 'inew', 'closed', 'next', 'sext', 'nsure', 'outn']
Y = lambda v: v == 0


def instrument(src):
    for anchor, prt, where in PATCHES:
        assert src.count(anchor) == 1, anchor
        src = src.replace(anchor, {'b': prt + anchor, 'a': anchor + prt, 'r': prt}[where])
    return src


def run(name, path):
    for t in NAMES:
        RC.TAGS[RC.dots(RC.atom(t))] = t
    ev, twice = RC.events(path)
    stack = []                   # open `+compile-scc-in`: (S, set of members, hit)
    cnt = Counter(); bad = []; case = None
    seen_out = {}                # (frame id, b) -> outs of its sweep calls, for `outn`
    frames = 0
    for tag, n in ev:
        if tag == 'case':
            case = RC.cord(n) if isinstance(n, int) else RC.cord(n[0]); continue
        if tag == 'i25e':
            S, hit, mem = RC.tup(n, 3)
            frames += 1
            stack.append((S, set(RC.lst(mem)), Y(hit), frames))
            if not Y(hit):
                cnt['csi-miss'] += 1
                cnt['csi-miss-one' if len(RC.lst(mem)) == 1 else 'csi-miss-multi'] += 1
                if len(stack) > 1:
                    cnt['csi-miss-nested'] += 1
            else:
                cnt['csi-hit'] += 1
            continue
        if tag == 'i25x':
            assert stack and stack[-1][0] == n, (case, n)
            stack.pop(); continue
        if tag == 'i19s':
            S, b, mode, nodes, rows = RC.tup(n, 5)
            cnt['i19s'] += 1
            for row in RC.lst(rows):
                t, tot, fal = RC.tup(row, 3)
                t = RC.cord(t)
                cnt['i19 ' + t] += tot
                if fal:
                    cnt['i19F ' + t] += fal
                    bad.append((case, 'i19s', t, S, b))
                if t in ('sf11', 'sfm') and tot:
                    cnt['i19s-with-' + t] += 1
            continue
        P = set().union(*[f[1] for f in stack[:-1]]) if len(stack) > 1 else set()
        if tag == 'i25s':
            S, b, mode, inl, ikeep, outk, outs = RC.tup(n, 7)
            assert stack[-1][0] == S and b in stack[-1][1]
            mode = MODES[mode]; outs = RC.lst(outs)
            key = 'sweep' + mode.capitalize()
            cnt[key] += 1
            cnt[key + '-konst'] += len(RC.lst(outk))
            if P:
                cnt[key + '-P'] += 1
            cnt[key + '-outs'] += len(outs)
            fails = [f for f, v in (('inl', inl), ('ikeep', ikeep)) if not Y(v)]
            if any(o in P for o in outs):
                fails.append('out-in-progress')
            seen_out.setdefault((stack[-1][3], b), set()).update(outs)
            for f in fails:
                cnt[key + ' F ' + f] += 1
                bad.append((case, key, f, S, b))
            if fails:
                cnt[key + '-bad'] += 1
            continue
        if tag == 'i25d':
            f = RC.tup(n, 18)
            S, b, keep = f[0], f[1], f[2]
            vals = dict(zip(DFLD, f[3:14]))
            newn, sx, kmiss, outs = RC.lst(f[14]), RC.lst(f[15]), RC.lst(f[16]), RC.lst(f[17])
            assert stack[-1][0] == S and b in stack[-1][1]
            loop = not (len(stack[-1][1]) == 1 and (stack[-1][3], b) not in seen_out)
            key = 'doneCall' if loop else 'doneOne'
            cnt[key] += 1
            if P:
                cnt[key + '-P'] += 1
            allp = P | stack[-1][1]
            fails = [k for k in DFLD if not Y(vals[k])]
            if any(k in allp for k in newn):
                fails.append('new-nary-in-progress')
            if any(k not in allp for k in sx):
                fails.append('sure-without-nary')
            if any(o in P for o in outs):
                fails.append('out-in-progress')
            so = seen_out.get((stack[-1][3], b), set())
            if not so <= set(outs):
                fails.append('sweep-out-not-done-out')
            for x in fails:
                cnt[key + ' F ' + x] += 1
                bad.append((case, key, x, S, b))
            if fails:
                cnt[key + '-bad'] += 1
            cnt[key + '-new-nary'] += len(newn)
            cnt[key + '-kmiss'] += len(kmiss)
            if kmiss:
                cnt[key + '-kmiss-calls'] += 1
            continue
    assert not stack
    return cnt, bad, twice


def summ(args):
    P = print
    P('loopleaf.py (track I25): the pill-side statements of the loop, executed at every call of')
    P('`member` (fields: the docstring of tools/hoon/loopleaf.py).  A pair is one call of `member`.')
    for a in args:
        name, path = a.split('=', 1)
        cnt, bad, twice = run(name, path)
        P()
        P('== %s%s' % (name, ' (two equal evaluations, the first kept)' if twice else ''))
        P('`+compile-scc-in`: %d hits, %d misses (%d one-member, %d multi-member; %d nested under an open one)' % (
            cnt['csi-hit'], cnt['csi-miss'], cnt['csi-miss-one'], cnt['csi-miss-multi'], cnt['csi-miss-nested']))
        P('| statement | pairs run | with bells in progress | failing |')
        P('|---|---|---|---|')
        for key, nm in (('sweepMay', '`sweepMay` (static: `inl`, `ikeep`, callees not in progress)'),
                        ('sweepMust', '`sweepMust` (the same)'),
                        ('doneCall', '`doneCall` (the `%done` run of a member of a swept SCC)'),
                        ('doneOne', 'the `%done` run of a one-bell SCC with no sweep (K\'s `OneRunS`; not `LoopOwn`)')):
            P('| %s | %d | %d | %d |' % (nm, cnt[key], cnt[key + '-P'], cnt[key + '-bad']))
        P('outside callees at the sweeps: %d (may) + %d (must); new `nary` keys during `%%done` runs: %d' % (
            cnt['sweepMay-outs'], cnt['sweepMust-outs'], cnt['doneCall-new-nary'] + cnt['doneOne-new-nary']))
        P('`%%mean` bells outside the SCC with a CONSTANT trap (`mean-konst`: the compiler reads no need of them) at the '
          'sweeps: %d (may) + %d (must); at the `%%done` calls of swept SCCs %d such bells at %d calls have NO `nary` '
          'entry after the run (one-bell: %d at %d)' % (
              cnt['sweepMay-konst'], cnt['sweepMust-konst'], cnt['doneCall-kmiss'], cnt['doneCall-kmiss-calls'],
              cnt['doneOne-kmiss'], cnt['doneOne-kmiss-calls']))
        if cnt['i19s']:
            P('`sweepcls.py` clauses at %d sweep compiles (%d with a `%%11`, %d with a `%%mean`): %s' % (
                cnt['i19s'], cnt['i19s-with-sf11'], cnt['i19s-with-sfm'],
                ', '.join('%s %d/%d false' % (t, cnt['i19F ' + t], cnt['i19 ' + t])
                          for t in ('ax6', 'sf6', 'sf11', 'sfm', 'mp', 'cc', 'jet', 'nokey', 'soft', 'void'))))
        fl = sorted(k for k in cnt if ' F ' in k)
        if fl:
            P('FAILING FIELDS: ' + ', '.join('%s %d' % (k, cnt[k]) for k in fl))
            for r in bad[:12]:
                P('  case %s: %s field %s at S=%#x b=%#x' % r)
        else:
            P('no field false.')


if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    elif len(sys.argv) == 3:
        open(sys.argv[2], 'w').write(instrument(open(sys.argv[1]).read()))
    else:
        print(__doc__)
