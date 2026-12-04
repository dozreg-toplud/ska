#!/usr/bin/env python3
# usage: sweepleaf.py IN.hoon OUT.hoon      an instrumented copy of the library IN.hoon
#        sweepleaf.py --real OUT.hoon       a driver: cue, jam, flop, mink, ream of hoon.hoon,
#                                           poked as pessreal.hoon pokes them
#        sweepleaf.py --small OUT.hoon      a driver for the smallest inputs: `miss1` (a loop that
#                                           calls itself and a function not yet compiled), `ring1`
#                                           (one `~/` gate that calls itself), `ring2` (one that
#                                           calls itself and another `~/` gate); the `~%` cores are
#                                           built by the poked formula, so the poke registers them
#                                           (`call.cole` gets the bells)
#        sweepleaf.py --sum NAME=out.txt .. the table of the runs (committed: sweepleaf.txt)
#        sweepleaf.py --show out.txt CASE   every record of one case
#
# Track I17, 2026-12-04 (LEDGER 10 row 17, the leaves `sweepMay` / `sweepMust` of `LoopHyp`,
# `lemmas/Glue/SccFinalOf.lean`).  The leaves are `SweepLeft` (`CompSccLoopSweepA.lean`) or, on the
# gate that allows a callee compiled inside the run, `SweepLeftT` (`CompRunShapeSweepT.lean`).  Both
# ask, at EVERY direct call `[%2 p q [~ c k]]` of the nomm `+inlined` returns for a member in a
# `%may` / `%must` compile (`SweepLeftT` also at every `%mean`, under hints too):
#   callee  `SweepLeft`: c is a member of the SCC or a HIT of `nary.cache` at the cache `+inlined`
#           leaves; `SweepLeftT`: a member, or a bell with K's leaf `SweepMissStep` (a miss is
#           compiled inside `+run-shape`)
#   cole    c has NO entry in `call.cole.jets.long-ska`
#   jet     `xs.jet c = false`: the model's `jet` is "the ring of c has a hot driver",
#           `?=(^ (biff (~(get by call.cole.jets.long-ska) c) ~(get by jets-hot)))`
# Track I18, 2026-12-04 (LEDGER 10.3 F6): the clause `cole` is GONE from `SweepCallLeftT` /
# `MeanLeftT`.  The branch takes K's `RinAt ctx c rin` (`lemmas/Compiler/CompRunDirectRing.lean`) of
# the callee: its `call.cole` entry is a unit `rin`, and a ring has NO entry in `jets-hot`,
#   rin     `=/  rin  (~(get by call.cole.jets.long-ska) c)  ?~(rin & !(~(has by jets-hot) u.rin))`
# which the loop gate proves of every bell (`rinAt_sweep`) from "no ring has a hot driver".  The
# count of calls where it is false is column (R): it must be 0.
# Track I18, the `%done` pass: a third print, in `+run` (it runs in `%done` compiles and in
# `+compiled-mono` only), at every direct call it compiles (not dropped), after the soft test:
#   [%i18r S b c mono key in-scc cole hot sof]
# `sof`: the call is SOFT.  K's record of a non-soft direct call (`CallOkTNG`,
# `lemmas/Compiler/CompRunTNGClass.lean`) takes `RinAt`; his record of a soft tail call
# (`SoftCallOk`, `lemmas/Compiler/CompRunSoftChain.lean`) asks `env.ring c = none` and NO
# `call.cole` entry, so `cole` and `sof` together is a call outside it (the second table).
# This script counts, by execution, the calls at which each clause is false.  Two prints, raw
# nouns, bells as their mugs, loobeans `0` (yes) / `1` (no):
#   [%i17s S b mode calls]     in `member`, right after `+inlined`, at a `%may` / `%must` compile:
#                              every direct call and `%mean` of the nomm (the walk of `ShapeOKQT`),
#                              each `[c mean key in-scc nary cole hot rin]`: `mean` a `%mean`, `key` a
#                              cell memo key (`+run-shape` then does not ask `+callee-need`),
#                              `nary`: `nary.cache` of the cache `+inlined` returned holds c,
#                              `rin`: K's `RinAt` (below)
#   [%i17d S b c mean key in-scc nary cole hot rin]
#                              in `+run-shape`, where the direct call (not dropped) and the `%mean`
#                              (no constant product) get the callee's need: `nary` is read from
#                              `nary.cache.gen` AT THAT MOMENT, so `in-scc` no, `key` no, `hot` no,
#                              `nary` no is a miss that `+callee-compiled` compiles right there
# `+run-shape` runs in sweep compiles only (`dedicated-shape-pass` is defined, `shape-check` is not).
#
#   sccloop.py OUT; sweepleaf.py OUT/lib.hoon OUT/lib-i17.hoon
#   heavy.sh 4G env RUNHOON_LIB=OUT/lib-i17.hoon runhoon.sh OUT/ck.hoon 900 > out.txt
# (`runhoon.sh` evaluates the driver twice: `--sum` keeps the first evaluation.)
import re
import sys
from collections import Counter, OrderedDict

A_MEM = '    =^  =nomm  cache  (inlined b long-ska jets-hot cache)\n'
P_MEM = '''    ~?  !?=(%done mode)
      ^-  *
      =/  cs=(list [c=bell mean=? key=?])
        |-  ^-  (list [c=bell mean=? key=?])
        ?-    nomm
            [^ *]    (weld $(nomm -.nomm) $(nomm +.nomm))
            [%0 *]   ~
            [%1 *]   ~
            [%2 *]
          =/  r  (weld $(nomm p.nomm) $(nomm q.nomm))
          ?~  info.nomm  r
          [[b.u.info.nomm | ?=([~ ^] k.u.info.nomm)] r]
        ::
            [%3 *]   $(nomm p.nomm)
            [%4 *]   $(nomm p.nomm)
            [%5 *]   (weld $(nomm p.nomm) $(nomm q.nomm))
            [%6 *]   :(weld $(nomm p.nomm) $(nomm q.nomm) $(nomm r.nomm))
            [%7 *]   (weld $(nomm p.nomm) $(nomm q.nomm))
            [%10 *]  (weld $(nomm q.p.nomm) $(nomm q.nomm))
            [%11 *]
          ?@  p.nomm  $(nomm q.nomm)
          (weld $(nomm q.p.nomm) $(nomm q.nomm))
        ::
            [%12 *]  (weld $(nomm p.nomm) $(nomm q.nomm))
            [%mean *]
          [[b.nomm & |] (weld $(nomm p.nomm) $(nomm q.nomm))]
        ==
      :*  %i17s  (mug scc)  (mug b)  mode
          %+  turn  cs
          |=  [c=bell mean=? key=?]
          :*  (mug c)  mean  key
              (~(has in scc) c)
              (~(has by nary.cache) c)
              (~(has by call.cole.jets.long-ska) c)
              ?=(^ (biff (~(get by call.cole.jets.long-ska) c) ~(get by jets-hot)))
              =/  rin  (~(get by call.cole.jets.long-ska) c)
              ?~(rin & !(~(has by jets-hot) u.rin))
          ==
      ==
'''
A_CALL = '''        =^  ned=need-ordered  gen
          ?:  ?=([~ ^] k.u.info.nomm)  [this+~ gen]
          (callee-need b-callee)
        ::  as +run does ($soft-call)
'''
P_CALL = '''        ~&  ^-  *
            :*  %i17d  (mug scc)  (mug b)  (mug b-callee)  |
                ?=([~ ^] k.u.info.nomm)
                (~(has in scc) b-callee)
                (~(has by nary.cache.gen) b-callee)
                (~(has by call.cole.jets.long-ska) b-callee)
                ?=(^ (biff (~(get by call.cole.jets.long-ska) b-callee) ~(get by jets-hot)))
                =/  rin  (~(get by call.cole.jets.long-ska) b-callee)
                ?~(rin & !(~(has by jets-hot) u.rin))
            ==
'''
A_MEAN = '''      =^  ned=need-ordered  gen
        ?^  (mean-konst b.nomm k.nomm)  [[%none ~] gen]
        (callee-need b.nomm)
      ::  as +run does ($soft-call)
'''
P_MEAN = '''      ~?  ?=(~ (mean-konst b.nomm k.nomm))
        ^-  *
        :*  %i17d  (mug scc)  (mug b)  (mug b.nomm)  &  |
            (~(has in scc) b.nomm)
            (~(has by nary.cache.gen) b.nomm)
            (~(has by call.cole.jets.long-ska) b.nomm)
            ?=(^ (biff (~(get by call.cole.jets.long-ska) b.nomm) ~(get by jets-hot)))
            =/  rin  (~(get by call.cole.jets.long-ska) b.nomm)
            ?~(rin & !(~(has by jets-hot) u.rin))
        ==
'''
A_RUN = '''      =^  call-blocks=$@(@uwoo [opt=@uwoo pes=[sub=@uvre o=@uwoo]])  gen
'''
P_RUN = '''      ~&  ^-  *
          :*  %i18r  (mug scc)  (mug b)  (mug b-callee)  mono  ?=(^ key)
              (~(has in scc) b-callee)  ?=(^ rin)
              ?=(^ (biff rin ~(get by jets-hot)))  sof
          ==
'''
REAL = r'''::  Track I17 (2026-12-04): the driver of pessreal.hoon with a raw [%case nam]
::  print before each case; run with a library of sweepleaf.py as RUNHOON_LIB
::
=/  cases=(list [nam=@tas gat=*])
  :~  [%cue cue]
      [%jam jam]
      [%flop flop]
      [%mink mink]
      [%ream ream]
  ==
|-  ^-  @
?~  cases  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  [8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''
SMALL = r'''::  Track I17 (2026-12-04): the smallest inputs at which a clause of
::  `SweepCallLeft` is false.  %miss1: the loop of `ad` calls itself and the
::  loop of `dc`, which no compile has been to: +run-shape compiles it.
::  %ring1, %ring2: loops whose members have rings; the poked formula builds
::  the core, so the analysis registers it (as the cases of sccreal.py
::  --pess-fast).  Run with a library of sweepleaf.py
::
=/  cases=(list [nam=@tas fol=*])
  :~  :-  %miss1
      =>  *[@ @]
      !=
      =/  s  .
      =/  cor
        =>  ~
        |%
        ++  ad  |=([a=@ b=@] |-(?:(.=(0 a) b $(a (dc a), b .+(b)))))
        ++  dc  |=(a=@ =|(b=@ |-(?:(.=(a .+(b)) b $(b .+(b))))))
        --
      (ad:cor s)
      :-  %ring1
      =>  *
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %ra  ~  ~
        |%
        ++  f  ~/  %f  |=(l=* ?@(l 0 (f +.l)))
        --
      (f:cor s)
      :-  %ring2
      =>  *
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %rb  ~  ~
        |%
        ++  f  ~/  %f  |=(l=* ?@(l 0 (f (g +.l))))
        ++  g  ~/  %g  |=(l=* ?@(l 1 (g -.l)))
        --
      (f:cor s)
  ==
|-  ^-  @
?~  cases  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
~&  [%registered (turn new |=([pax=path tem=sock clue=*] pax)) %cole ~(wyt by call.cole.jets.long-ska.state)]
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''


def atom(s):
    return int.from_bytes(s.encode(), 'little')


def dots(n):
    return f'{n:,}'.replace(',', '.')


def cord(n):
    s = b''
    while n:
        s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


TAGS = {dots(atom(t)): t for t in ('i17s', 'i17d', 'i18r', 'case')}


def parse(t):
    toks = re.findall(r'\[|\]|[0-9.]+|~', t)
    pos = [0]

    def one():
        x = toks[pos[0]]; pos[0] += 1
        if x == '[':
            xs = []
            while toks[pos[0]] != ']':
                xs.append(one())
            pos[0] += 1
            r = xs[-1]
            for y in reversed(xs[:-1]):
                r = (y, r)
            return r
        if x == '~':
            return 0
        return int(x.replace('.', ''))
    return one()


def lst(n):
    out = []
    while n != 0:
        out.append(n[0]); n = n[1]
    return out


def tup(n, k):
    out = []
    for _ in range(k - 1):
        out.append(n[0]); n = n[1]
    return out + [n]


def events(path):
    """The records of this script and the `[%case nam]` of the drivers, first evaluation."""
    ls = []; cur = None; dep = 0; keep = False
    for l in open(path, errors='replace'):
        l = l.rstrip('\n')
        if cur is None:
            if not l.startswith('['):
                continue
            m = re.match(r'\[\s*([0-9.]+)', l)
            keep = bool(m) and m.group(1) in TAGS
            cur = ''
        if keep:
            cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep <= 0:
            if keep:
                ls.append(cur.strip())
            cur = None; dep = 0
    h = len(ls) // 2
    twice = bool(h) and ls[:h] == ls[h:]
    if twice:
        ls = ls[:h]
    out = []
    for l in ls:
        n = parse(l)
        out.append((TAGS[dots(n[0])], n[1]))
    return out, twice


FIELDS = ['mean', 'key', 'in', 'nary', 'cole', 'hot', 'rin']


RUNS = []    # the `%i18r` records of the file `load` read last: (case, S, b, call)


def load(path):
    """Per case: static records (case, S, b, mode, [call]) and dynamic (case, S, b, call);
    a call is a dict c, mean, key, in, nary, cole, hot, rin (booleans)."""
    evs, twice = events(path)
    case = '-'; stat = []; dyn = []; cases = []
    del RUNS[:]
    for tag, a in evs:
        if tag == 'case':
            case = cord(a); cases.append(case)
        elif tag == 'i17s':
            s, b, mode, calls = tup(a, 4)
            cl = []
            for c in lst(calls):
                v = tup(c, 8)
                d = {'c': v[0]}
                d.update({f: x == 0 for f, x in zip(FIELDS, v[1:])})
                cl.append(d)
            stat.append((case, s, b, cord(mode), cl))
        elif tag == 'i18r':
            v = tup(a, 9)
            d = {'c': v[2]}
            d.update({f: x == 0 for f, x in zip(['mono', 'key', 'in', 'cole', 'hot', 'sof'], v[3:])})
            RUNS.append((case, v[0], v[1], d))
        else:
            v = tup(a, 10)
            d = {'c': v[2]}
            d.update({f: x == 0 for f, x in zip(FIELDS, v[3:])})
            dyn.append((case, v[0], v[1], d))
    return cases, stat, dyn, twice


def miss_s(d):
    """`SweepCallLeft.callee` is false: outside the SCC and no entry at the cache of `+inlined`."""
    return not d['in'] and not d['nary']


def miss_d(d):
    """`+callee-compiled` takes its miss branch inside `+run-shape`."""
    return not d['in'] and not d['nary'] and not d['key'] and not d['hot']


if sys.argv[1] in ('--real', '--small'):
    open(sys.argv[2], 'w').write(REAL if sys.argv[1] == '--real' else SMALL)
    sys.exit(0)

if sys.argv[1] == '--show':
    cases, stat, dyn, twice = load(sys.argv[2])
    f = lambda d: '%d %s' % (d['c'], ' '.join(k for k in FIELDS if d[k]) or '-')
    for (case, s, b, mode, cl) in stat:
        if case == sys.argv[3]:
            print('member %d of SCC %d, %%%s: %d calls' % (b, s, mode, len(cl)))
            for d in cl:
                print('    ' + f(d))
    for (case, s, b, d) in dyn:
        if case == sys.argv[3]:
            print('run-shape of %d (SCC %d) asks %s' % (b, s, f(d)))
    sys.exit(0)

if sys.argv[1] == '--sum':
    print('sweepleaf.py --sum: the clauses of `SweepCallLeft` / `SweepCallLeftT` at the direct calls and')
    print('`%mean`s of sweep compiles (`%may` / `%must` runs of `member`), by execution.')
    print()
    print('comp   sweep compiles;  calls  direct calls and `%mean`s in their `+inlined` nomms')
    print('(a)    callee outside the SCC with NO entry of `nary.cache` at the cache `+inlined` leaves')
    print('       (`SweepCallLeft.callee` false); of those `key` at a cell memo key, `mean` at a `%mean`')
    print('(a-run) misses `+callee-compiled` COMPILES inside `+run-shape` (asked, no entry at that moment)')
    print('(b)    callee WITH an entry of `call.cole` (a registered bell; until track I18 the clause')
    print('       `cole` of both records asked for none); `mem` of those the callee is a member')
    print('(b-run) the same at the calls `+run-shape` asks the need of')
    print('(c)    callee whose ring has a hot driver (`jet` false); `jets-hot` is `~` in every run here')
    print('(R)    K\'s `RinAt` FALSE (what the branch asks since track I18 in place of `cole`: the')
    print('       `call.cole` entry is a unit and a ring has no `jets-hot` entry), at the calls of the')
    print('       nomms and at the calls `+run-shape` asks the need of together')
    print()
    hdr = '%-14s %5s %5s %6s | %5s %4s %4s %6s | %5s %4s %6s | %3s | %3s' % (
        'corpus', 'cases', 'comp', 'calls', '(a)', 'key', 'mean', 'a-run', '(b)', 'mem', 'b-run', '(c)', '(R)')
    print(hdr)
    runrows = []
    rtot = Counter()
    wit = OrderedDict()
    tot = Counter()
    for ix, arg in enumerate(sys.argv[2:]):
        name, path = arg.split('=', 1)
        cases, stat, dyn, twice = load(path)
        rn = [x[3] for x in RUNS]
        rrow = [len(rn), sum(d['mono'] for d in rn), sum(d['sof'] for d in rn), sum(d['cole'] for d in rn),
                sum(d['cole'] and d['in'] for d in rn), sum(d['cole'] and d['sof'] for d in rn),
                sum(d['hot'] for d in rn)]
        for i, v in enumerate(rrow):
            rtot[i] += v
        runrows.append((name, rrow))
        fs = [(x[0], x[2], x[3]['c']) for x in RUNS if x[3]['cole'] and x[3]['sof']]
        if fs and 'd-soft' not in wit:
            wit['d-soft'] = (0, 0, ix, 0, name, fs[0][0], fs[0][1], '-run', fs[0][2])
        calls = [(case, s, b, mode, d) for (case, s, b, mode, cl) in stat for d in cl]
        a = [x for x in calls if miss_s(x[4])]
        bb = [x for x in calls if x[4]['cole']]
        cc = [x for x in calls if x[4]['hot']] + [x for x in dyn if x[3]['hot']]
        ar = [x for x in dyn if miss_d(x[3])]
        br = [x for x in dyn if x[3]['cole']]
        rr = [x for x in calls if not x[4]['rin']] + [x for x in dyn if not x[3]['rin']]
        row = [len(cases), len(stat), len(calls), len(a), sum(x[4]['key'] for x in a),
               sum(x[4]['mean'] for x in a), len(ar), len(bb), sum(x[4]['in'] for x in bb), len(br), len(cc),
               len(rr)]
        for i, v in enumerate(row):
            tot[i] += v
        print('%-14s %5d %5d %6d | %5d %4d %4d %6d | %5d %4d %6d | %3d | %3d%s' % (
            (name,) + tuple(row) + ('' if twice else '   (one evaluation)',)))
        # the smallest witnesses: fewest calls in the member's nomm
        size = {(case, s, b, mode): len(cl) for (case, s, b, mode, cl) in stat}
        mem = {}
        for (case, s, b, mode, cl) in stat:
            mem.setdefault((case, s), set()).add(b)
        for key, xs in (('a', a), ('b', bb)):
            for x in xs:
                k = (size[x[:4]], len(mem[x[:2]]), ix, cases.index(x[0]) if x[0] in cases else -1,
                     name, x[0], x[2], x[3], x[4]['c'])
                if key not in wit or k < wit[key]:
                    wit[key] = k
        for x in ar:
            # the static size of that member's nomm (any mode)
            n = min([len(cl) for (case, s, b, mode, cl) in stat if (case, b) == (x[0], x[2])] or [0])
            k = (n, len(mem.get(x[:2], ())), ix, cases.index(x[0]) if x[0] in cases else -1,
                 name, x[0], x[2], '-', x[3]['c'])
            if 'a-run' not in wit or k < wit['a-run']:
                wit['a-run'] = k
    print('%-14s %5d %5d %6d | %5d %4d %4d %6d | %5d %4d %6d | %3d | %3d' % (('total',) + tuple(tot[i] for i in range(12))))
    print()
    print('The direct calls `+run` compiles (not dropped; `%done` compiles of `member` and `+compiled-mono`):')
    print('run    those calls;  mono  of them in `+compiled-mono`;  soft  the soft test is `&`')
    print('(d)    callee WITH an entry of `call.cole`;  mem  of those the callee is a member of the SCC')
    print('(d-soft) of (d) the SOFT ones: outside K\'s `SoftCallOk` (`env.ring c = none`, `CallNounMT`)')
    print('(d-hot) callee whose ring has a hot driver (`RinAt` false)')
    print()
    print('%-14s %6s %5s %5s | %5s %4s %7s | %6s' % ('corpus', 'run', 'mono', 'soft', '(d)', 'mem', 'd-soft', 'd-hot'))
    for name, rrow in runrows:
        print('%-14s %6d %5d %5d | %5d %4d %7d | %6d' % ((name,) + tuple(rrow)))
    print('%-14s %6d %5d %5d | %5d %4d %7d | %6d' % (('total',) + tuple(rtot[i] for i in range(7))))
    print()
    for key, k in wit.items():
        if key == 'd-soft':
            print('first (d-soft): corpus %s, case %s, member %d (in +run), callee %d' % (k[4], k[5], k[6], k[8]))
            continue
        print('smallest (%s): corpus %s, case %s, member %d (%s), callee %d; the member\'s nomm has %d calls, its SCC %d members' % (
            key, k[4], k[5], k[6], '%' + k[7] if k[7] != '-' else 'in +run-shape', k[8], k[0], k[1]))
    sys.exit(0)

src = open(sys.argv[1]).read()
for anchor, prt in ((A_MEM, P_MEM), (A_CALL, P_CALL), (A_MEAN, P_MEAN), (A_RUN, P_RUN)):
    assert src.count(anchor) == 1, (anchor, src.count(anchor))
    if anchor is A_MEM:
        src = src.replace(anchor, anchor + prt)
    else:
        src = src.replace(anchor, prt + anchor)
open(sys.argv[2], 'w').write(src)
