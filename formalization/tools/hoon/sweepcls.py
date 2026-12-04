#!/usr/bin/env python3
# usage: sweepcls.py IN.hoon OUT.hoon       an instrumented copy of the library IN.hoon
#        sweepcls.py --sum NAME=out.txt ..  the table of the runs (committed: sweepcls.txt)
#        sweepcls.py --show out.txt CASE    every record of one case
#        sweepcls.py --lean4 SHAPE.lean     clause (iv) on a shape dump: a scratch Lean file (below)
#
# Track I19, 2026-12-04 (LEDGER 10 row 17, the leaves `sweepMay` / `sweepMust` of `LoopHyp`): the
# clauses of `SweepLeftT` (`lemmas/Compiler/CompRunShapeSweepT.lean`) that `sweepleaf.py` does not
# count, at the nomm `+inlined` returns for a member in a `%may` / `%must` compile, each evaluated
# in Hoon by a transcription of its Lean definition, on the code table `code.long-ska` of that
# moment (`xs.cod` is the nomm of the entry, `CodeNomms`; `env.cod` its `pure` flag):
#
#  (ii)  `RsClsF env CODE nm` (`CompRunShapeClassF.lean`), per node:
#        ax6    `%6`: `Bake.NoAx0 q` and `Bake.NoAx0 r` (no `%10` at axis `0` anywhere in a branch)
#        sf6    `%6`: `SfClosed xcod 3 q` and `SfClosed xcod 3 r`
#        sf11   `%11` (static and dynamic): `SfClosed xcod 3 q`
#        sfm    `%mean`: `SfClosed xcod 3 q` and `SfClosed xcod 3 p`
#        mp     `%mean`: `MeanPure` (a cell `k` asks a code entry of the trap's bell)
#        cc     every direct call: a code entry of the callee (`CodePure` and `env.cod b = some _`).
#               `CallCode CODE .. nm` asks it of the calls not under `%12` / `%mean`, `RsClsF` asks
#               `CallCode` of both sons of every `%12` and `%mean`: together, every direct call
#  (iii) `SweepCallLeftT`, per direct call (the walk of `ShapeOKQT`, `sup` the `p` of the nearest
#        `%7` whose `q` holds the call):
#        jet    `xs.jet c = false` (no hot driver at the callee's ring; column (c) of sweepleaf.py)
#        nokey  the calls with key `~` (the count the next two are asked at)
#        soft   key `~`: `SfClosed xcod 3 (made p sup)`
#        void   key `~`: `less.c` is not `%void`
#
# `SfClosed cod d n` (`lemmas/Ska/SofModel.lean`): `SfNoAx0 n` (no `%10` at axis `0` on the PRODUCT
# PATH: both sides of a cons, the branches of `%6`, the `q` of `%7` / `%11` / `%mean`, both sons of
# `%10`) and, when `d > 0`, every direct callee on that path has a code entry whose nomm is
# `SfClosed` at `d - 1`.  `+sound-far` crashes exactly where it is false and the need reaches the
# node (`(cap 0)` in `+need-ord-edit`, `got` of a missing entry), so it is a sufficient condition.
#
# One print in `member`, right after `+inlined`, at a `%may` / `%must` compile, raw nouns, the
# bells as their mugs:   [%i19s S b mode nodes [[tag total false] ..]]
# `nodes` is the number of records the walk made (the size used to pick the smallest input).
#
#   sweepcls.py OUT/lib.hoon OUT/lib-i19.hoon
#   heavy.sh 4G env RUNHOON_LIB=OUT/lib-i19.hoon runhoon.sh OUT/ck.hoon 900 > out.txt
# with the libraries and drivers of `sweepleaf.py`'s eleven corpora (its README row).
# (`runhoon.sh` evaluates the driver twice: `--sum` keeps the first evaluation.)
#
# Clause (iv), `(lazeReal ..).isSome`, is the model's own run: it is evaluated in Lean on the dumps
# of `sccreal.py --shape-lib` (`lemmas/Ska/SccLoopShapeCheck.lean`, the guard `colOk`).
import re
import sys
from collections import Counter, OrderedDict

A_MEM = '    =^  =nomm  cache  (inlined b long-ska jets-hot cache)\n'
P_MEM = '''    ~?  !?=(%done mode)
      ^-  *
      =/  cod  code.long-ska
      =/  nax
        |=  n=_nomm
        ^-  ?
        ?-    n
            [^ *]      &($(n -.n) $(n +.n))
            [%0 *]     &
            [%1 *]     &
            [%2 *]     &($(n p.n) $(n q.n))
            [%3 *]     $(n p.n)
            [%4 *]     $(n p.n)
            [%5 *]     &($(n p.n) $(n q.n))
            [%6 *]     &($(n p.n) $(n q.n) $(n r.n))
            [%7 *]     &($(n p.n) $(n q.n))
            [%10 *]    &(!=(0 p.p.n) $(n q.p.n) $(n q.n))
            [%11 *]    ?@(p.n $(n q.n) &($(n q.p.n) $(n q.n)))
            [%12 *]    &($(n p.n) $(n q.n))
            [%mean *]  &($(n p.n) $(n q.n))
        ==
      =/  sna
        |=  n=_nomm
        ^-  ?
        ?+    n  &
            [^ *]      &($(n -.n) $(n +.n))
            [%6 *]     &($(n q.n) $(n r.n))
            [%7 *]     $(n q.n)
            [%11 *]    $(n q.n)
            [%mean *]  $(n q.n)
            [%10 *]    &(!=(0 p.p.n) $(n q.p.n) $(n q.n))
        ==
      =/  sfb
        |=  n=_nomm
        ^-  (list bell)
        ?+    n  ~
            [^ *]      (weld $(n -.n) $(n +.n))
            [%6 *]     (weld $(n q.n) $(n r.n))
            [%7 *]     $(n q.n)
            [%11 *]    $(n q.n)
            [%mean *]  $(n q.n)
            [%10 *]    (weld $(n q.p.n) $(n q.n))
            [%2 *]     ?~(info.n ~ [b.u.info.n ~])
        ==
      =/  sfc
        |=  [d=@ n=_nomm]
        ^-  ?
        ~+
        ?.  (sna n)  |
        ?:  =(0 d)  &
        =/  bs  (sfb n)
        |-  ^-  ?
        ?~  bs  &
        =/  e  (~(get by cod) i.bs)
        ?~  e  |
        ?.  ^$(d (dec d), n nomm.u.e)  |
        $(bs t.bs)
      =/  evs
        =/  sup=(unit _nomm)  ~
        |-  ^-  (list [t=@ ok=?])
        ?-    nomm
            [^ *]    (weld $(nomm -.nomm) $(nomm +.nomm))
            [%0 *]   ~
            [%1 *]   ~
            [%2 *]
          =/  r  (weld $(nomm p.nomm) $(nomm q.nomm))
          ?~  info.nomm  r
          =/  c  b.u.info.nomm
          =/  hot  ?=(^ (biff (~(get by call.cole.jets.long-ska) c) ~(get by jets-hot)))
          =/  r  [[%cc (~(has by cod) c)] [%jet !hot] r]
          ?^  k.u.info.nomm  r
          =/  mad  ?:(&(?=([%0 %1] p.nomm) ?=(^ sup)) u.sup p.nomm)
          [[%nokey &] [%soft (sfc 3 mad)] [%void !?=(%void less.c)] r]
        ::
            [%3 *]   $(nomm p.nomm)
            [%4 *]   $(nomm p.nomm)
            [%5 *]   (weld $(nomm p.nomm) $(nomm q.nomm))
            [%6 *]
          :+  [%ax6 &((nax q.nomm) (nax r.nomm))]
            [%sf6 &((sfc 3 q.nomm) (sfc 3 r.nomm))]
          :(weld $(nomm p.nomm) $(nomm q.nomm) $(nomm r.nomm))
        ::
            [%7 *]   (weld $(nomm p.nomm) $(nomm q.nomm, sup `p.nomm))
            [%10 *]  (weld $(nomm q.p.nomm) $(nomm q.nomm))
            [%11 *]
          :-  [%sf11 (sfc 3 q.nomm)]
          ?@  p.nomm  $(nomm q.nomm)
          (weld $(nomm q.p.nomm) $(nomm q.nomm))
        ::
            [%12 *]  (weld $(nomm p.nomm) $(nomm q.nomm))
            [%mean *]
          :+  [%sfm &((sfc 3 q.nomm) (sfc 3 p.nomm))]
            [%mp |(?=(~ k.nomm) (~(has by cod) b.nomm))]
          (weld $(nomm p.nomm) $(nomm q.nomm))
        ==
      :*  %i19s  (mug scc)  (mug b)  mode  (lent evs)
          %+  turn  `(list @)`~[%ax6 %sf6 %sf11 %sfm %mp %cc %jet %nokey %soft %void]
          |=  t=@
          :+  t
            (lent (skim evs |=([a=@ ok=?] =(a t))))
          (lent (skim evs |=([a=@ ok=?] &(=(a t) !ok))))
      ==
'''
TAGL = ['ax6', 'sf6', 'sf11', 'sfm', 'mp', 'cc', 'jet', 'nokey', 'soft', 'void']


def atom(s):
    return int.from_bytes(s.encode(), 'little')


def dots(n):
    return f'{n:,}'.replace(',', '.')


def cord(n):
    s = b''
    while n:
        s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


TAGS = {dots(atom(t)): t for t in ('i19s', 'case')}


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


def load(path):
    """(cases, records, twice): a record is (case, S, b, mode, nodes, {tag: (total, false)})."""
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
    case = '-'; cases = []; recs = []
    for l in ls:
        n = parse(l)
        if TAGS[dots(n[0])] == 'case':
            case = cord(n[1]); cases.append(case)
            continue
        s, b, mode, nodes, cnt = tup(n[1], 5)
        d = {}
        for c in lst(cnt):
            t, tot, bad = tup(c, 3)
            d[cord(t)] = (tot, bad)
        assert sorted(d) == sorted(TAGL), d
        recs.append((case, s, b, cord(mode), nodes, d))
    return cases, recs, twice


if sys.argv[1] == '--show':
    cases, recs, twice = load(sys.argv[2])
    for (case, s, b, mode, nodes, d) in recs:
        if case == sys.argv[3]:
            print('member %d of SCC %d, %%%s, %d records: %s' % (
                b, s, mode, nodes, ' '.join('%s %d/%d' % (t, d[t][1], d[t][0]) for t in TAGL)))
    sys.exit(0)

if sys.argv[1] == '--sum':
    print('sweepcls.py --sum: the clauses of `SweepLeftT` that are facts of the nomm `+inlined` returns and')
    print('of the code table, at the sweep compiles (`%may` / `%must` runs of `member`), by execution.')
    print('Each column: FALSE / asked.  (ii) is `RsClsF` and `CallCode`, (iii) `SweepCallLeftT`.')
    print()
    print('comp   sweep compiles')
    print('ax6    (ii) `%6` nodes: `Bake.NoAx0` of both branches')
    print('sf6    (ii) `%6` nodes: `SfClosed xcod 3` of both branches')
    print('sf11   (ii) `%11` nodes: `SfClosed xcod 3 q`')
    print('sfm    (ii) `%mean` nodes: `SfClosed xcod 3 q` and `SfClosed xcod 3 p`')
    print('mp     (ii) `%mean` nodes: `MeanPure` (a cell `k` asks a code entry of the trap\'s bell)')
    print('cc     (ii) direct calls: the callee has a code entry (`CodePure`; `CallCode` and the')
    print('       `CallCode` clauses of `RsClsF` at `%12` / `%mean` together)')
    print('jet    (iii) direct calls: the callee\'s ring has no hot driver')
    print('soft   (iii) direct calls with key `~`: `SfClosed xcod 3 (made p sup)`')
    print('void   (iii) direct calls with key `~`: `less` of the callee is not `%void`')
    print()
    cols = ['ax6', 'sf6', 'sf11', 'sfm', 'mp', 'cc', 'jet', 'soft', 'void']
    print('%-10s %5s %5s | %s' % ('corpus', 'cases', 'comp', ' '.join('%9s' % c for c in cols)))
    tot = Counter(); wit = OrderedDict(); bad_comp = Counter(); nrec = 0; ncomp = 0; ncases = 0
    for ix, arg in enumerate(sys.argv[2:]):
        name, path = arg.split('=', 1)
        cases, recs, twice = load(path)
        row = Counter()
        for (case, s, b, mode, nodes, d) in recs:
            for t in cols:
                row[t, 0] += d[t][0]; row[t, 1] += d[t][1]
                if d[t][1]:
                    bad_comp[t] += 1
                    k = (nodes, ix, name, case, b, mode, d[t][1], d[t][0])
                    if t not in wit or k < wit[t]:
                        wit[t] = k
            assert d['soft'][0] == d['nokey'][0] == d['void'][0] and d['cc'][0] == d['jet'][0]
        for k, v in row.items():
            tot[k] += v
        ncomp += len(recs); ncases += len(cases)
        print('%-10s %5d %5d | %s%s' % (name, len(cases), len(recs),
              ' '.join('%9s' % ('%d/%d' % (row[c, 1], row[c, 0])) for c in cols),
              '' if twice else '   (one evaluation)'))
    print('%-10s %5d %5d | %s' % ('total', ncases, ncomp, ' '.join('%9s' % ('%d/%d' % (tot[c, 1], tot[c, 0])) for c in cols)))
    print()
    for t in cols:
        if t in wit:
            k = wit[t]
            print('FALSE %s: at %d sweep compiles; smallest: corpus %s, case %s, member %d (%%%s), %d of %d false, the walk of its nomm has %d records' % (
                t, bad_comp[t], k[2], k[3], k[4], k[5], k[6], k[7], k[0]))
    if not wit:
        print('No clause is false at any sweep compile.')
    sys.exit(0)

if sys.argv[1] == '--lean4':
    # usage: sweepcls.py --lean4 SHAPE.lean > CHECK.lean     clause (iv) on a shape dump, in Lean:
    # SHAPE.lean is the output of `sccreal.py --shape-lean out.txt` for a run of a driver on the
    # library of `sccreal.py OUT --shape-lib` (the driver prints `[%case nam]` before and the code
    # table `[%code ..]` after each case).  CHECK.lean holds the records and one `#eval`: the number
    # of sweep compiles, those the decoder fails on, those where `lazeRealG` (fuel 64, the dumped
    # views, outside callees and code table: `colOk` of `SccLoopShapeCheck.lean`) is `none`
    # (clause (iv) FALSE), those where it is not the compiler's `(collapsed, sur)`, and the
    # case and bell of each.  Two rows: over `TSet`, the canonical treap, which folds the looks in
    # the compiler's order (track I20: the row that counts), and over the list set `LS`, the
    # control (another order: `ring6` differs there).
# (give `--hint` to `--shape-lean`: it keeps the bell of a `%mean`'s trap among the callees)
    # case and bell of each.  Run: `heavy.sh 3G lake env lean CHECK.lean` (a scratch file).
    t = open(sys.argv[2]).read()
    ns = 'Formalization.SkaModel.SccLoop.ShapeData'
    assert t.count('import lemmas.Ska.SccLoopShape\n') == 1 and t.count('namespace ' + ns + '\n') == 1
    t = t.replace('import lemmas.Ska.SccLoopShape\n', 'import lemmas.Ska.SccLoopShapeCheck\n')
    i = t.index('structure ShapeRec where'); j = t.index('def s0 : ShapeRec where')
    i = t.rindex('/--', 0, i)
    t = t[:i] + t[j:]
    t = t.replace('namespace ' + ns + '\n', 'namespace Formalization.SkaModel.SccLoop.SweepCls\n'
                  'open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop\n'
                  'open Formalization.SkaModel.SccLoop.RealCheck\n'
                  'open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)\n'
                  'open Formalization.SkaModel.SccLoop.ShapeCheck (decode)\n')
    assert t.count('end ' + ns) == 1
    t = t.replace('end ' + ns, r"""def codeOfX (cs : String) : List (Noun × Noun × Bool) :=
  (((codes.find? (·.1 == cs)).map (·.2)).getD []).filterMap fun s =>
    match nounOfStr s with
    | Noun.cell k (Noun.cell n p) => some (k, n, p == A 0)
    | _ => none

def xOf (cs : String) (mem out : List Ent) : ShapeX :=
  ⟨fun b => ((look (mem ++ out) b.toNoun).map (·.jet)).getD false,
   fun b => ((codeOfX cs).find? (·.1 == b.toNoun)).bind fun p => nommOf p.2.1⟩

/-- The environment of a compile: the dumped views and outside callees, the `pure` flag that
`+hinted` and `+mean-konst` read from the code table where it has the bell (the trap of a `%mean`
with a constant product is never compiled, so the views do not hold it). -/
def envX (cs : String) (mem out : List Ent) : CallEnv :=
  let e := envOf mem out
  { e with cod := fun b => match (codeOfX cs).find? (·.1 == b.toNoun) with
      | some x => some x.2.2
      | none => e.cod b }

/-- `0` the model gives the compiler's `(collapsed, sur)`, `2` it is `none` (clause (iv) false), `3`
the record does not decode, `11` / `12` / `13` it gives another `collapsed` / `sur` / both. -/
def lazeK (S : Type) [HoonSet S] (r : ShapeRec) : Nat :=
  match decode r with
  | none => 3
  | some d =>
    match lazeRealG (S := S) (xOf r.cs d.mem d.out) d.mode (envX r.cs d.mem d.out) ⟨d.nm, d.cape, d.data, 64⟩ with
    | none => 2
    | some p => if p == (d.col, d.sur) then 0 else 10 + (if p.1 == d.col then 0 else 1) + (if p.2 == d.sur then 0 else 2)

def tally (S : Type) [HoonSet S] (nm : String) :=
  let ks := recs.map fun r => (lazeK S r, r.cs, r.b, r.must)
  (nm, "compiles", ks.length, "undecoded", (ks.filter (·.1 == 3)).length, "iv-false", (ks.filter (·.1 == 2)).length,
    "differs", (ks.filter (·.1 > 10)).length, ks.filter (·.1 != 0))

#eval tally Formalization.Compiler.TSet "TSet"
#eval tally LS "LS"

end Formalization.SkaModel.SccLoop.SweepCls""")
    sys.stdout.write(t)
    sys.exit(0)

src = open(sys.argv[1]).read()
assert src.count(A_MEM) == 1, src.count(A_MEM)
open(sys.argv[2], 'w').write(src.replace(A_MEM, A_MEM + P_MEM))
