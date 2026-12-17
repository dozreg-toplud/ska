#!/usr/bin/env python3
# usage: sccreal.py OUTDIR [--extra]     then   (--extra: the 8 cases of EXTRA instead of sccloop.py's,
#   and --lean out.txt --extra > lemmas/Ska/SccLoopMedeData.lean;  --flag: the cases of FLAG, soft
#   calls with tries, and a print [%sf o free tries] at +soft-free in +soft-emit; then
#   --lean out.txt --flag > lemmas/Ska/SccLoopFlagData.lean)
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 900 > out.txt
#   tools/hoon/sccreal.py --lean out.txt > lemmas/Ska/SccLoopRealData.lean
#   sccreal.py OUTDIR --tally-lib, the same run, then
#   tools/hoon/sccreal.py --tally out.txt        (the entries of +run-shape per case of the nomm
#                                                 and goal, in %must and %may compiles: each
#                                                 counted under the mode of the last member begun)
# The %done compiles of the members of real SCCs (README Gaps 21.14, the model memDoneM of
# lemmas/Ska/SccLoopReal.lean), on the 18 formulas of sccloop.py.  The instrumented copy of the
# library prints, as raw nouns:
#   [%case nam]                  before each case
#   [%dn S b less nomm laz ord ned-final need-new sur o nosoft mem out]
#                                in member, on the %done path (lines 3530 to 3539): the bell
#                                (its mug), less.b, the nomm, laz.nex, +shape-collapse of laz,
#                                ned-final, need-new, the raw sur, o, =(~ soft.gen) after the
#                                run; mem: each member [bell view-need view-sure pure jet];
#                                out: each key of nary.cache [bell need sure pure jet]
#   [%ds S b soft]               right after: ~(tap by soft.gen) after the run, each [o soft-call]
#   [%dp S b prev np]            at the product: the previous entry's need (or ~) and
#                                need-pessimized
#   [%dc S b soft mug wyt]       in finish after +coerce-lazy: ~(tap by soft.gen), the mug and size of
#                                blocks.gen; [%dd S b mug wyt] the same after +soft-done
#   [%dz S b need n-args blocks] the straight of (finish ~), its blocks as ~(tap by blocks)
#   [%fin S entries]             the needs of the entries the final pass returns (as mugs)
#   [%rs tag]                    (with --tally) each case of +run-shape entered
# Track S6 (2026-12-09): `sccreal.py OUTDIR --pess --falls` the same for the two `pess0` gates of
# softrun.py with a live fall (u4-8, u5-41), run as --pess is, output tools/hoon/pessdump-falls.txt;
# then (MANIFEST row `pessfalls`) sccreal.py --pess-lean-falls tools/hoon/pessdump-falls.txt
#   > lemmas/Glue/SoftContractFallsData.lean
# The final pass pessimizes (track I6, LEDGER 10 `scc`, 2026-12-01; the model `coerceSoftM` /
# `finPes` of lemmas/Ska/CoerceSoft.lean):
#   sccreal.py OUTDIR --pess         the two cases of pessfinal.py (`r4-9`, `r5-57`), the prints
#                                    above and
#   [%cs S b words]                  in finish around +coerce-soft, the jam (+rip 10) of [b u.pessimized ned.bak
#                                    o re-gen bo-gen rin coerced re-gen' bo-gen' blocks']: the bell,
#                                    the inputs, the counters of gen before, the ring of the bell
#                                    in call.cole, the product, the counters after and the blocks
#                                    the arm emitted (those with a label from bo-gen on)
#   [%dq S b need n-args blocks]     the straight of (finish `need-pessimized)
#   sccreal.py OUTDIR --pess-real    `ream` as tools/hoon/pessreal.hoon pokes it, with the print
#                                    [%cs ..] only, at the two members PESS_REAL of its eight
#                                    (the bells hold the parser: half a megabyte of jam, and
#                                    313 billion cells as a tree: --pess-lean writes them as a
#                                    table of shared nodes; pessdump-ream.txt is the output of
#                                    the first of the two evaluations of runhoon.sh)
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 900 > tools/hoon/pessdump.txt
#   (the same with --pess-real > tools/hoon/pessdump-ream.txt; both committed dumps are the
#   output of the first of the two evaluations of runhoon.sh), then (MANIFEST row `pessdata`)
#   tools/hoon/sccreal.py --pess-lean tools/hoon/pessdump.txt tools/hoon/pessdump-ream.txt
#                          tools/hoon/pessdump-fast.txt > lemmas/Ska/SccLoopPessData.lean
#   sccreal.py OUTDIR --hint         (track I8) the cases of HINT: n-ary members with hints that +run
#                                    keeps (%spot, %mean, %12), and [%code ..] after the last case;
#                                    the dump is tools/hoon/scchintdump.txt (the records of the first of
#                                    the two evaluations, one per line: `sccreal.py --hint-dump OUT.txt`),
#                                    then (MANIFEST row `hintdata`)
#   tools/hoon/sccreal.py --lean tools/hoon/scchintdump.txt --hint > lemmas/Ska/SccLoopHintData.lean
#   sccreal.py OUTDIR --pess-fast    (track I7) the same two SCCs as %fast-registered gates (FASTCK):
#                                    the bells have rings in call.cole, so +coerce-soft ends in %jsf
#                                    and the members call one another by ring; the prints of --pess,
#   [%co S b words]                  the jam of ~(tap by call.cole.jets.long-ska) before each %done
#                                    compile, and
#   [%cd S b words]                  the record of [%cs ..] for a call of +coerce-soft on the same
#                                    sample with mode.gen = %drop (pessdump-fast.txt: the first of
#                                    the two evaluations)
#   sccreal.py OUTDIR --hint --one   (track I11) the conjuncts of `Compiler.OneCalleeS` that the compiler can
#                                    check by execution: the prints of --hint and
#   [%oc S b one noself sccs code inl nary sure sur]
#                                    in member on the %done path, after the run: the SCC is [b ~ ~];
#                                    b is not among its own calls; sccs.cache holds [~ scc] at b; the
#                                    nomm +inlined returned is the nomm of the code entry; inl.cache
#                                    holds it; b is not a key of nary.cache; nor of sure.cache (loobeans,
#                                    0 is yes); the raw sur
#   [%oe entries]                    after each case: [mug-of-bell need (unit sure)] of every key of
#                                    nary.cache (what a later caller reads)
#   sccreal.py --one-check OUT.txt   one line per %done compile and a summary (tools/hoon/onecallee.txt)
#   sccreal.py OUTDIR --hint [--one] --reg SET   (track X7) the REGISTERED corpus of regport.py (X3's
#                                    regcorpus.py: the boot poke of hoon.hoon, then gates poked
#                                    through their arm; SET as regport.py's --set) in place of the
#                                    cases of HINT, each poked by `+poke %full` (call.cole holds the
#                                    rings of hoon.hoon's registered arms), the caches emptied
#                                    before each case as here; OUTDIR/lib.hoon also gets regport.py's
#                                    tag at the head of +ska-poke, OUTDIR/test.hoon is the driver, run
#                                    by runhoonreg.sh; one more print
#   [%dr S b rin mem-rings out-rings]  after %ds: the ring of b in call.cole (a unit), and those of
#                                    the members and of the keys of nary.cache, in the order of
#                                    the lists of %dn
#   tools/hoon/sccreal.py --lean OUT.txt --hint --reg > lemmas/Ska/SccLoopHintRegData.lean
#                                    (namespace HintRegData; the records with their rings)
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(os.path.join(D, '..', '..', '..'))
sys.setrecursionlimit(100000)


def cord(n):
    s = b''
    while n:
        s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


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


def ns(n):
    """A noun as the compact string the Lean parser reads: atoms in decimal, cells [h t]."""
    out = []
    st = [n]
    while st:
        x = st.pop()
        if isinstance(x, str):
            out.append(x); continue
        if isinstance(x, tuple):
            out.append('[')
            st.append(']'); st.append(x[1]); st.append(' '); st.append(x[0])
        else:
            out.append(str(x))
    return ''.join(out)


def records(path):
    raw = open(path).read().split('\n')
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
    # a print that is no raw noun (`[%x6same %.y]` of regport.py's prelude, --reg) is skipped
    ls = [l for l in ls if not l.startswith('[%')]
    h = len(ls) // 2
    if h and ls[:h] == ls[h:]:
        ls = ls[:h]
    return [parse(l) for l in ls]


# with --hint the bell of the trap of a %mean counts as a callee: the deferred %mean reads the
# need of its arm (+callee-need, line 4326), so the record's `out` must hold it (track I9)
MEANB = '--hint' in sys.argv


def callees(nm, acc):
    """The bells of the direct calls of a nomm (noun), in order."""
    st = [nm]
    while st:
        n = st.pop()
        if not isinstance(n, tuple):
            continue
        h, t = n
        if isinstance(h, tuple):
            st.append(h); st.append(t); continue
        if h in (0, 1):
            continue
        if h == 2:
            p, (q, info) = t
            if info != 0:
                b = info[1][0]
                if b not in acc: acc.append(b)
            st.append(p); st.append(q); continue
        if h in (3, 4):
            st.append(t); continue
        if h in (5, 7, 12):
            st.append(t[0]); st.append(t[1]); continue
        if h == 6:
            st.append(t[0]); st.append(t[1][0]); st.append(t[1][1]); continue
        if h == 10:
            st.append(t[0][1]); st.append(t[1]); continue
        if h == 11:
            p, (q, body) = t
            if isinstance(p, tuple):
                st.append(p[1])
            st.append(q); continue
        if h == 1851876717:
            # [%mean p b q body k]: the trap and the hinted formula (the body is raw Nock, the
            # bell of the trap is no direct call: kept only with --hint, MEANB)
            p, (b, (q, _)) = t
            if MEANB and b not in acc: acc.append(b)
            st.append(p); st.append(q); continue
        # others: walk every cell (bells found by the %2 shape only)
        st.append(t)
    return acc


# with --rep a set of a laze is printed in the order `+rep:in` folds it (the node, its left
# subtree, its right subtree: the order of `+inter1-to-inter2`, which does not commute), not
# sorted: `SccLoopShapeCheck.lazeN` then compares the model's order with the compiler's (track I20)
REP = '--rep' in sys.argv


def tset(n):
    """A treap set as a list noun: sorted, or with --rep in the order of `+rep:in`."""
    xs = []; st = [n]
    while st:
        x = st.pop()
        if isinstance(x, tuple):
            xs.append(x[0]); st.append(x[1][1]); st.append(x[1][0])
    r = 0
    for v in reversed(xs if REP else sorted(set(xs))):
        r = (v, r)
    return r


def lazen(l):
    """A laze with its sets as sorted lists (the flat laze of design Q: the node and the entries
    `[o way sure]`)."""
    (ned, lok), ents = l
    es = [(o, (way, (n, tset(k)))) for (o, (way, (n, k))) in lst(ents)]
    r = 0
    for x in reversed(es):
        r = (x, r)
    return ((ned, tset(lok)), r)


def cue(a):
    """The noun of a jam (an int), without recursion on the depth of lists."""
    m = {}

    def mat(pos):
        if (a >> pos) & 1:
            return 0, 1
        c = 0
        while (a >> (pos + c)) & 1 == 0:
            c += 1
        b = pos + c + 1
        ln = ((a >> b) & ((1 << (c - 1)) - 1)) | (1 << (c - 1)) if c > 1 else 1
        b2 = b + c - 1
        return (a >> b2) & ((1 << ln) - 1), 2 * c + ln

    def rd(pos):
        if (a >> pos) & 1 == 0:
            v, w = mat(pos + 1); m[pos] = v; return v, w + 1
        if (a >> (pos + 1)) & 1 == 0:
            h, wh = rd(pos + 2); t, wt = rd(pos + 2 + wh); v = (h, t); m[pos] = v
            return v, 2 + wh + wt
        p, w = mat(pos + 2); return m[p], w + 2
    return rd(0)[0]


def unrip(ws):
    """The atom of its words of 1024 bits (+rip 10), least significant first."""
    a = 0
    for i, w in enumerate(lst(ws)):
        a |= w << (1024 * i)
    return a


def collect(evs):
    """The %done compiles of a dump, in order: %dn with its %ds, %dc, %dz, %dp, and, at a
    pessimized member, %cs (the call of +coerce-soft, cued) and %dq."""
    case = None; recs = []; pend = {}
    for e in evs:
        tag = cord(e[0])
        if tag == 'case':
            case = cord(e[1]); continue
        if tag == 'dn':
            S, (b, (less, (nomm, (laz, (ord_, (nedf, (nn, (sur, (o, (nosoft, (mem, out))))))))))) = e[1]
            recs.append(dict(case=case, b=b, less=less, nomm=nomm, laz=laz, ord=ord_, nedf=nedf,
                             nn=nn, sur=sur, o=o, nosoft=nosoft, mem=lst(mem), out=lst(out)))
            pend[(S, b)] = recs[-1]
        elif tag == 'ds':
            S, (b, sl) = e[1]
            pend[(S, b)]['soft'] = lst(sl)
        elif tag == 'dc':
            S, (b, (sl, _)) = e[1]
            for r in reversed(recs):
                if r['b'] == b and 'csoft' not in r:
                    r['csoft'] = lst(sl); break
        elif tag == 'dz':
            S, (b, (zn, (za, zb))) = e[1]
            for r in reversed(recs):
                if r['b'] == b and 'zneed' not in r:
                    r['zneed'] = zn; r['znargs'] = za; r['zblocks'] = lst(zb); break
        elif tag == 'cs':
            S, (b, j) = e[1]
            for r in reversed(recs):
                if r['b'] == b and 'cs' not in r:
                    r['cs'] = cue(unrip(j)); break
        elif tag == 'cd':
            S, (b, j) = e[1]
            for r in reversed(recs):
                if r['b'] == b and 'cd' not in r:
                    r['cd'] = cue(unrip(j)); break
        elif tag == 'co':
            S, (b, j) = e[1]
            pend[(S, b)]['cole'] = lst(cue(unrip(j)))
        elif tag == 'dq':
            S, (b, (bel, (pz, (qn, (qa, qb))))) = e[1]
            for r in reversed(recs):
                if r['b'] == b and 'qneed' not in r:
                    r['bell'] = bel; r['pes'] = pz; r['qneed'] = qn; r['qnargs'] = qa; r['qblocks'] = lst(qb); break
        elif tag == 'dr':
            S, (b, (rin, (mr, orr))) = e[1]
            r = pend[(S, b)]
            r['rin'] = rin; r['memr'] = lst(mr); r['outr'] = lst(orr)
        elif tag == 'dp':
            S, (b, (prev, np)) = e[1]
            r = pend.pop((S, b))
            r['prev'] = prev; r['np'] = np
    return recs


def putrec(nm, r):
    """One `DoneRec`."""
    cal = callees(r['nomm'], [])
    out = [x for x in r['out'] if x[0] in cal]
    print('def %s : DoneRec where' % nm)
    print('  cs := "%s"\n  b := %d' % (r['case'], r['b']))
    for k in ('less', 'nomm', 'laz', 'ord', 'nedf', 'nn', 'sur'):
        print('  %s := "%s"' % (k, ns(r[k])))
    print('  o := %d\n  nosoft := %s' % (r['o'], 'true' if r['nosoft'] == 0 else 'false'))
    print('  mem := [%s]' % ', '.join('"%s"' % ns(x) for x in r['mem']))
    print('  out := [%s]' % ', '.join('"%s"' % ns(x) for x in out))
    print('  prev := "%s"\n  np := "%s"' % (ns(r['prev']), ns(r['np'])))
    print('  soft := [%s]' % ', '.join('"%s"' % ns(x) for x in r.get('soft', [])))
    print('  csoft := [%s]' % ', '.join('"%s"' % ns(x) for x in r.get('csoft', [])))
    print('  zneed := "%s"\n  znargs := %d' % (ns(r.get('zneed', 0)), r.get('znargs', 0)))
    print('  zblocks := [%s]\n' % ', '.join('"%s"' % ns(x) for x in r.get('zblocks', [])))


class Tab:
    """The shared nodes of big nouns (hash-consed): entry k is an atom or a pair of earlier
    entries.  `ref(n)` is the string of a noun, with `#k` for a subnoun of more than `lim` cells."""
    def __init__(self, lim=64):
        self.lim = lim; self.idx = {}; self.ents = []; self.byid = {}; self.size = {}; self.keep = []

    def add(self, n):
        """The entry of `n` (iterative, memoized on the object and on the structure)."""
        st = [(n, False)]
        while st:
            x, done = st.pop()
            if isinstance(x, tuple):
                if id(x) in self.byid:
                    continue
                if not done:
                    st.append((x, True)); st.append((x[1], False)); st.append((x[0], False)); continue
                key = (self.add(x[0]), self.add(x[1]))
                sz = 1 + self.size[key[0]] + self.size[key[1]]
            else:
                key = ('a', x); sz = 1
            k = self.idx.get(key)
            if k is None:
                k = len(self.ents); self.idx[key] = k; self.ents.append(key); self.size[k] = sz
            if isinstance(x, tuple):
                self.byid[id(x)] = k; self.keep.append(x)
        return self.byid[id(n)] if isinstance(n, tuple) else self.idx[('a', n)]

    def ref(self, n):
        out = []; st = [n]
        while st:
            x = st.pop()
            if isinstance(x, str):
                out.append(x); continue
            if isinstance(x, tuple):
                k = self.add(x)
                if self.size[k] > self.lim:
                    self.used.add(k); out.append('#%d' % k); continue
                out.append('[')
                st.append(']'); st.append(x[1]); st.append(' '); st.append(x[0])
            else:
                out.append(str(x))
        return ''.join(out)

    used = set()

    def text(self):
        """The entries the `#k` reach, renumbered in order: `N ` an atom, `i.j ` a cell."""
        need = set(); st = list(self.used)
        while st:
            k = st.pop()
            if k in need:
                continue
            need.add(k)
            if self.ents[k][0] != 'a':
                st.extend(self.ents[k])
        new = {}; out = []
        for k in sorted(need):
            new[k] = len(out)
            e = self.ents[k]
            out.append(str(e[1]) if e[0] == 'a' else '%d.%d' % (new[e[0]], new[e[1]]))
        return new, ' '.join(out) + ' '


def putcs(nm, case, c, ns=ns):
    """One `CsRec`, from the cued noun of a %cs print (`ns`: the string of a noun)."""
    b, (pz, (ned, (o, (re0, (bo0, (rin, (coe, (re1, (bo1, blocks))))))))) = c
    nxt, (((cned, z0), (z1, z2)), (z3, first)) = coe
    assert cord(nxt) == 'next' and (z0, z1, z2, z3) == (0, 0, 0, 0), coe
    print('def %s : CsRec where' % nm)
    print('  cs := "%s"\n  bell := "%s"\n  np := "%s"\n  ned := "%s"' % (case, ns(b), ns(pz), ns(ned)))
    print('  o := %d\n  re := %d\n  bo := %d\n  rin := "%s"' % (o, re0, bo0, ns(rin)))
    print('  cned := "%s"\n  first := %d\n  re1 := %d\n  bo1 := %d' % (ns(cned), first, re1, bo1))
    print('  blocks := [%s]\n' % ', '.join('"%s"' % ns(x) for x in lst(blocks)))


if sys.argv[1] == '--shape-lean':
    evs = records(sys.argv[2])
    case = None; recs = []; pend = {}; codes = {}
    for e in evs:
        tag = cord(e[0])
        if tag == 'case':
            case = cord(e[1]); continue
        if tag == 'sm':
            S, (b, (mode, (bel, (nomm, (l, (col, (shp, (sur, (idg, (sofs, (mem, out))))))))))) = e[1]
            r = dict(case=case, b=b, mode=cord(mode), less=bel[0], bell=bel, nomm=nomm, l=lazen(l), col=col, shape=shp,
                     sur=sur, idg=idg, sofs=sorted(lst(sofs)), mem=lst(mem), out=lst(out))
            recs.append(r); pend[(S, b)] = r
        elif tag == 'sp':
            S, (b, (mode, (keep, (was, (sur, (moved, (prev, (np, chg)))))))) = e[1]
            r = pend.pop((S, b))
            assert r['mode'] == cord(mode)
            r.update(keep=keep, was=was, fsur=sur, moved=moved, prev=prev, np=np, chg=chg)
        elif tag == 'code':
            codes[case] = lst(e[1])
    assert not pend, len(pend)
    # `--ns NAME`: the records of another dump, in the namespace NAME, with the structure
    # `ShapeRec` of `SccLoopShapeData.lean` (track I20: the cut dump `shapering6.txt`)
    NS = sys.argv[sys.argv.index('--ns') + 1] if '--ns' in sys.argv else None
    # the base module imports no model (track MOD, 2026-12-17): a check that imports any model can import the data
    print('import lemmas.Ska.SccLoopShapeData\n' if NS else '-- no import: the records are strings and numbers, read by the checks (track MOD, 2026-12-17)\n')
    print('/-! Generated by `tools/hoon/sccreal.py --shape-lean` from the dump of `sccreal.py OUT --shape-lib`')
    print('    (the `%must` and `%may` compiles of `member`, README Gaps 21.18).  Nouns are strings read by')
    print('    `SccLoopRealCheck.nounOfStr`; the sets of a `laze` are %s. -/\n'
          % ('lists in the order of `+rep:in`' if REP else 'sorted lists'))
    print('namespace Formalization.SkaModel.SccLoop.%s\n' % (NS or 'ShapeData'))
    if NS:
        print('open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)\n')
    if not NS:
        print('/-- One sweep compile: the case, the bell\'s mug, the mode, `less.b`, the nomm, the `laze` of')
        print('`+run-shape` (`l`), `collapsed`, `shape`, the raw `sur` (`+sure-of` of `sure.l`), `id-gen` and')
        print('`sofs` after the run, the views of the members and the outside callees `[bell need sure pure jet]`')
        print('(`jet` as `+run-shape` reads it); at the product `keep`, `was`, the `sur` put, `moved`, the entry')
        print('(`~` or `[~ need]`), the need put `np` and `chg`. -/')
        print('structure ShapeRec where\n  cs : String\n  b : Nat\n  must : Bool\n  bell : String\n  less : String\n  nomm : String')
        print('  l : String\n  col : String\n  shape : String\n  sur : String\n  idg : Nat\n  sofs : List Nat')
        print('  mem : List String\n  out : List String\n  keep : Bool\n  was : String\n  fsur : String')
        print('  moved : Bool\n  prev : String\n  np : String\n  chg : Bool\n')
    names = []
    for i, r in enumerate(recs):
        nm = 's%d' % i; names.append(nm)
        print('def %s : ShapeRec where' % nm)
        print('  cs := "%s"\n  b := %d\n  must := %s' % (r['case'], r['b'], 'true' if r['mode'] == 'must' else 'false'))
        for k in ('bell', 'less', 'nomm', 'l', 'col', 'shape', 'sur'):
            print('  %s := "%s"' % (k, ns(r[k])))
        print('  idg := %d\n  sofs := [%s]' % (r['idg'], ', '.join(str(x) for x in r['sofs'])))
        print('  mem := [%s]' % ', '.join('"%s"' % ns(x) for x in r['mem']))
        cal = callees(r['nomm'], [])
        print('  out := [%s]' % ', '.join('"%s"' % ns(x) for x in r['out'] if x[0] in cal))
        print('  keep := %s\n  was := "%s"\n  fsur := "%s"' % ('true' if r['keep'] == 0 else 'false', ns(r['was']), ns(r['fsur'])))
        print('  moved := %s\n  prev := "%s"\n  np := "%s"' % ('true' if r['moved'] == 0 else 'false', ns(r['prev']), ns(r['np'])))
        print('  chg := %s\n' % ('true' if r['chg'] == 0 else 'false'))
    print('def recs : List ShapeRec := [%s]\n' % ', '.join(names))
    # the code table of each case, restricted to the bells the case's compiles reach
    print('/-- Per case, `[bell nomm pure]` of the code table entries the compiles reach. -/')
    print('def codes : List (String × List String) := [')
    rows = []
    for cs, ents in codes.items():
        tab = {k: (n, p) for (k, (n, p)) in ents}
        reach = []
        for r in recs:
            if r['case'] == cs:
                callees(r['nomm'], reach)
        i = 0
        while i < len(reach):
            if reach[i] in tab:
                callees(tab[reach[i]][0], reach)
            i += 1
        rows.append('  ("%s", [%s])' % (cs, ', '.join('"%s"' % ns((k, tab[k])) for k in reach if k in tab)))
    print(',\n'.join(rows) + ']\n')
    print('end Formalization.SkaModel.SccLoop.%s' % (NS or 'ShapeData'))
    sys.exit(0)

def putpess(recs, pre):
    names = []
    for i, r in enumerate(recs):
        putrec('%sd%d' % (pre, i), r)
        putcs('%sc%d' % (pre, i), r['case'], r['cs'])
        assert r['cs'][0] == r['bell'] and r['cs'][1][0] == r['pes']
        print('def %sp%d : PessRec where\n  d := %sd%d\n  c := %sc%d' % (pre, i, pre, i, pre, i))
        print('  qneed := "%s"\n  qnargs := %d' % (ns(r['qneed']), r['qnargs']))
        print('  qblocks := [%s]' % ', '.join('"%s"' % ns(x) for x in r['qblocks']))
        if 'cole' in r:
            print('  cole := [%s]' % ', '.join('"%s"' % ns(x) for x in r['cole']))
        print()
        names.append('%sp%d' % (pre, i))
    return names

# track SR2 (2026-12-09): the bells of the pessimized straights WITH A FALL, for the reads analysis
# `Glue.Reads.readsSelf` (Glue/SoftRebuild.lean).  `--reads-lib OUTDIR` adds to OUTDIR/lib.hoon (the
# library of `softrun.py OUTDIR --falls ..`, which prints [%xcase ..], [%xpess ..], [%xforced ..],
# [%xfall ..]) one raw print in +coerce-soft, where it makes n > 0 tries:
#   [%rq mug n dropping words]   words: the jam (+rip 10) of [b need-pessimized ned.nex], the bell,
#                                the pessimized need (`c.need` of the straight) and the baked need
# and one in `finish` at every pessimized `%done` compile, before the call of +coerce-soft:
#   [%rn mug need-new]           the plain need (`c0.need` of the plain straight, `np0` of F2)
# `--reads-lean OUT.txt NS` the Lean records (namespace Formalization.SkaModel.Glue.NS), one per
# distinct [mug jam], the nouns over one table of shared nodes (`tabStr`, as `--pess-lean`'s `real`).
RQ = '    ~?  ?=(^ req)  ^-(* [%rq (mug b) (lent req) dropping (rip 10 (jam [b need-pessimized ned.nex]))])'
RQ_AT = '    ?:  |(?=(~ req) dropping)  [[%next [[ned ~] ~ ~] [~ then.nex]] gen]'
RN = '      ~?  ?=(^ pessimized)  ^-(* [%rn (mug b) need-new])'
RN_AT = '      =/  res=next-resolved  [%next [[ned.bak ~] ~ ~] ~ o]'

if sys.argv[1] == '--reads-lib':
    p = os.path.join(sys.argv[2], 'lib.hoon')
    src = open(p).read().split('\n')
    k = [i for i in range(len(src)) if src[i] == RQ_AT]
    assert len(k) == 1 and RQ not in src, k
    src[k[0]:k[0]] = [RQ]
    k = [i for i in range(len(src)) if src[i] == RN_AT]
    assert len(k) == 1 and RN not in src, k
    src[k[0]:k[0]] = [RN]
    open(p, 'w').write('\n'.join(src))
    sys.exit(0)


def prints(path):
    """The prints of a run, each bracket-balanced print as one string, up to the first [%xdone ..]
    (the harness evaluates twice)."""
    out = []; cur = None; dep = 0
    for l in open(path, errors='replace'):
        if cur is None:
            if not l.startswith('['):
                continue
            cur = []
        cur.append(l.strip())
        dep += l.count('[') - l.count(']')
        if dep == 0:
            out.append(' '.join(cur)); cur = None
            if out[-1].startswith('[%xdone'):
                break
    return out


def cue_bits(a):
    """`cue` over the bits of the jam as a string (least significant first): linear time, for the
    bells that hold the parser (half a megabyte of jam each; `cue` shifts the whole atom per bit)."""
    bs = bin(a)[2:][::-1]; m = {}

    def mat(pos):
        if bs[pos] == '1':
            return 0, 1
        c = bs.index('1', pos) - pos
        b = pos + c + 1
        ln = (int(bs[b:b + c - 1][::-1] or '0', 2) | (1 << (c - 1))) if c > 1 else 1
        b2 = b + c - 1
        return int(bs[b2:b2 + ln][::-1] or '0', 2), 2 * c + ln

    def bit(pos):
        return bs[pos] if pos < len(bs) else '0'
    out = []; st = [('rd', 0)]
    # an iterative reader: ('rd', pos) reads a noun at pos and pushes (value, width)
    vals = []
    while st:
        op = st.pop()
        if op[0] == 'rd':
            pos = op[1]
            if bit(pos) == '0':
                v, w = mat(pos + 1); m[pos] = v; vals.append((v, w + 1))
            elif bit(pos + 1) == '0':
                st.append(('cell', pos)); st.append(('tl', pos)); st.append(('rd', pos + 2))
            else:
                p, w = mat(pos + 2); vals.append((m[p], w + 2))
        elif op[0] == 'tl':
            pos = op[1]; h, wh = vals[-1]
            st.append(('rd', pos + 2 + wh))
        else:
            pos = op[1]; t, wt = vals.pop(); h, wh = vals.pop()
            v = (h, t); m[pos] = v; vals.append((v, 2 + wh + wt))
    return vals[0][0]


def reads_recs(path):
    """The records of the `[%rq ..]` prints of a run (one per distinct bell and need), with the case,
    S5's `[%xforced ..]` and the plain need of the last `[%rn ..]` of the bell."""
    case = None; forced = {}; plain = {}; recs = []; seen = set()
    for t in prints(path):
        if t.startswith('[%xcase '):
            case = t[len('[%xcase %'):-1]
        elif t.startswith('[%xforced '):
            f = t.strip('[]').split()
            forced[int(f[1].replace('.', ''), 16)] = f[2] == '%.y'
        elif not t.startswith('[%'):
            e = parse(t)
            if cord(e[0]) == 'rn':
                plain[e[1][0]] = e[1][1]
            if cord(e[0]) != 'rq':
                continue
            m, (n, (drop, ws)) = e[1]
            key = (m, unrip(ws))
            if key in seen:
                continue
            seen.add(key)
            b, (np, ned) = cue_bits(key[1])
            recs.append(dict(case=case, mug=m, n=n, drop=drop == 0, forced=forced.get(m), b=b, np=np, ned=ned,
                             np0=plain[m]))
    return recs


if sys.argv[1] == '--reads-tsv':
    # the records for the sweep tools/sweeps/SoftReadsReg.lean (read at run time, no Lean file): the
    # first line the table of shared nodes, then one line per record, its fields separated by tabs:
    # case, mug, tries, dropping (1 yes), S5's forced (y, n or -), bell (with `#k`), need-pessimized,
    # the baked need, need-new
    recs = reads_recs(sys.argv[2])
    tab = Tab()
    rows = ['\t'.join([r['case'], str(r['mug']), str(r['n']), '1' if r['drop'] else '0',
                       {True: 'y', False: 'n', None: '-'}[r['forced']], tab.ref(r['b']), ns(r['np']), ns(r['ned']),
                       ns(r['np0'])]) for r in recs]
    new, text = tab.text()
    print(text)
    print(re.sub(r'#(\d+)', lambda m: '#%d' % new[int(m.group(1))], '\n'.join(rows)))
    sys.exit(0)

if sys.argv[1] == '--reads-lean':
    nsn = sys.argv[3]
    recs = reads_recs(sys.argv[2])
    tab = Tab()
    body = []
    for i, r in enumerate(recs):
        body.append('def r%d : ReadsRec where' % i)
        body.append('  cs := "%s"\n  mug := %d\n  tries := %d\n  drop := %s\n  forced := %s'
                    % (r['case'], r['mug'], r['n'], 'true' if r['drop'] else 'false',
                       {True: 'some true', False: 'some false', None: 'none'}[r['forced']]))
        body.append('  bell := "%s"\n  np := "%s"\n  ned := "%s"\n  np0 := "%s"\n'
                    % (tab.ref(r['b']), ns(r['np']), ns(r['ned']), ns(r['np0'])))
    new, text = tab.text()
    print('import lemmas.Ska.SccLoopPessCheck\n')
    print('/-! Generated by `tools/hoon/sccreal.py --reads-lean %s %s` (track SR2): the' % (sys.argv[2], nsn))
    print('    bells of the pessimized straights whose `+coerce-soft` makes tries (a fall), one record per')
    print('    distinct bell and need, from the `[%rq ..]` prints of `sccreal.py --reads-lib` on a library of')
    print('    `softrun.py OUT --falls`. -/\n')
    print('namespace Formalization.SkaModel.Glue.%s\n' % nsn)
    print('/-- A bell with a fall: the case, the mug of the bell, the tries of `+coerce-soft`, `dropping`,')
    print('S5\'s static test `[%xforced ..]` (the bell\'s sock forces every cell a try asks), the bell, the')
    print('pessimized need (`need-ordered`), the baked need of the compile (`need`, with registers) and the')
    print('plain need `need-new` (`[%rn ..]`).  The bell\'s `#k` are the entries of `tabStr`. -/')
    print('structure ReadsRec where\n  cs : String\n  mug : Nat\n  tries : Nat\n  drop : Bool')
    print('  forced : Option Bool\n  bell : String\n  np : String\n  ned : String\n  np0 : String\n')
    print('/-- The shared nodes: `N` an atom, `i.j` the cell of the entries `i` and `j`. -/')
    print('def tabStr : String := "%s"\n' % text)
    print(re.sub(r'#(\d+)', lambda m: '#%d' % new[int(m.group(1))], '\n'.join(body)))
    print('def recs : List ReadsRec := [%s]\n' % ', '.join('r%d' % i for i in range(len(recs))))
    print('end Formalization.SkaModel.Glue.%s' % nsn)
    sys.exit(0)

if sys.argv[1] == '--pess-lean-falls':
    # track S6: the pessimized compiles of the `pess0` gates whose fall is LIVE and taken with
    # `+mink` ending (track S5, softrun.py: u4-8, u5-41), from the dump of `sccreal.py OUT --pess
    # --falls` (tools/hoon/pessdump-falls.txt); the records of `--pess-lean`'s `PessRec`
    recs = [r for r in collect(records(sys.argv[2])) if 'cs' in r]
    print('import lemmas.Ska.SccLoopPessData\n')
    print('/-! Generated by `tools/hoon/sccreal.py --pess-lean-falls tools/hoon/pessdump-falls.txt` from the')
    print('    dump of `sccreal.py OUT --pess --falls` (track S6): the pessimized `%done` compiles of the')
    print('    `pess0` gates `u4-8`, `u5-41` of `softrun.py`, whose fall of `+coerce-soft` is live (track S5). -/\n')
    print('namespace Formalization.SkaModel.SccLoop.PessFalls\n')
    print('open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.PessData\n')
    names = putpess(recs, 'u')
    print('/-- The pessimized compiles of `u4-8` and `u5-41`. -/')
    print('def falls : List PessRec := [%s]\n' % ', '.join(names))
    print('end Formalization.SkaModel.SccLoop.PessFalls')
    sys.exit(0)

if sys.argv[1] == '--pess-lean':
    recs = [r for r in collect(records(sys.argv[2])) if 'cs' in r]
    real = []
    for e in records(sys.argv[3]):
        if cord(e[0]) == 'cs':
            real.append((e[1][1][0], cue(unrip(e[1][1][1]))))
    print('import lemmas.Ska.SccLoopRealData\n')
    print('/-! Generated by `tools/hoon/sccreal.py --pess-lean tools/hoon/pessdump.txt tools/hoon/pessdump-ream.txt`')
    print('    from the dumps of `sccreal.py OUT --pess` and `--pess-real` (the `%done` compiles that')
    print('    `member` finishes with a PESSIMIZED need, through `+coerce-soft`; LEDGER 10 `scc`). -/\n')
    print('namespace Formalization.SkaModel.SccLoop.PessData\n')
    print('open Formalization.SkaModel.SccLoop.RealData\n')
    print('/-- One call of `+coerce-soft` in `finish`: the case, the bell, `u.pessimized`, `ned.bak`, the')
    print('block `o`, `re-gen` and `bo-gen` before, the ring of the bell in `call.cole` (`~` or `[~ ring]`),')
    print('the need and the block of the product, the counters after, and the blocks the arm emitted')
    print('(`[o blob]`, those with a label from `bo-gen` on). -/')
    print('structure CsRec where\n  cs : String\n  bell : String\n  np : String\n  ned : String\n  o : Nat')
    print('  re : Nat\n  bo : Nat\n  rin : String\n  cned : String\n  first : Nat\n  re1 : Nat\n  bo1 : Nat')
    print('  blocks : List String\n')
    print('/-- A pessimized `%done` compile: the compile (`DoneRec`, with no `(finish ~)`), its call of')
    print('`+coerce-soft`, and the straight of ``(finish `need-pessimized)``: need, `n-args`, the blocks;')
    print('`cole` (the `%fast` cases only): `~(tap by call.cole.jets.long-ska)`, each `[bell ring]`. -/')
    print('structure PessRec where\n  d : DoneRec\n  c : CsRec\n  qneed : String\n  qnargs : Nat')
    print('  qblocks : List String\n  cole : List String := []\n')
    print('def recs : List PessRec := [%s]\n' % ', '.join(putpess(recs, '')))
    if len(sys.argv) > 4:
        # the %fast-registered cases (`--pess-fast`): the bell has a ring, the arm ends in %jsf
        frecs = [r for r in collect(records(sys.argv[4])) if 'cs' in r]
        names = putpess(frecs, 'f')
        print('/-- The pessimized `%done` compiles of the `%fast`-registered cases (`sccreal.py OUT --pess-fast`,')
        print('`tools/hoon/pessdump-fast.txt`): the bell has a ring in `call.cole`, `+coerce-soft` falls by `%jsf`. -/')
        print('def fast : List PessRec := [%s]\n' % ', '.join(names))
        dn = []
        for i, r in enumerate(frecs):
            putcs('x%d' % i, r['case'], r['cd']); dn.append('x%d' % i)
        print('/-- The same calls of `+coerce-soft` with `mode.gen` set to `%drop` (called by the instrumented')
        print('library on the sample of the real call: no compile reaches the arm in that mode). -/')
        print('def drops : List CsRec := [%s]\n' % ', '.join(dn))
    # the records of `ream`: the big subnouns as `#k`, entry k of the table of shared nodes
    import io
    tab = Tab(); rn = []; buf = io.StringIO(); so = sys.stdout; sys.stdout = buf
    for i, (b, c) in enumerate(real):
        putcs('q%d' % i, 'ream', c, tab.ref); rn.append('q%d' % i)
    sys.stdout = so
    new, text = tab.text()
    print('/-- The shared nodes of the nouns of `real`, in order: `N` an atom, `i.j` the cell of the')
    print('entries `i` and `j`; a `#k` in a string of `real` is the entry `k`.  (The bell of a function of')
    print('`ream` holds the parser: 183 thousand nodes, 313 billion cells as a tree.) -/')
    print('def tabStr : String := "%s"\n' % text)
    print(re.sub(r'#(\d+)', lambda m: '#%d' % new[int(m.group(1))], buf.getvalue()), end='')
    print('/-- The calls of `+coerce-soft` in the compile of `ream`. -/')
    print('def real : List CsRec := [%s]\n' % ', '.join(rn))
    print('end Formalization.SkaModel.SccLoop.PessData')
    sys.exit(0)

if sys.argv[1] == '--hint-dump':
    # the records of a run, the first evaluation, one per line (what `records` reads back); the
    # records of --one are left out, so the dump of a --hint --one run is the dump of a --hint run.
    # `--keep-cases a,b,..` (track X9): only the records of those cases (and of `boot`) and the code
    # table: the sweep `k0`, `k1`, .. of a --reg run is left out
    keep = sys.argv[sys.argv.index('--keep-cases') + 1].split(',') if '--keep-cases' in sys.argv else None
    on = True
    for e in records(sys.argv[2]):
        tag = cord(e[0])
        if keep is not None and tag == 'case':
            on = cord(e[1]) in keep + ['boot']
        if tag not in ('oc', 'oe') and (on or tag == 'code'):
            print(ns(e))
    sys.exit(0)

if sys.argv[1] == '--one-check':
    # track I11: the conjuncts of `OneCalleeS` the compiler checks by execution, per %done compile
    evs = records(sys.argv[2])
    case = None; rows = []; cur = {}
    for e in evs:
        tag = cord(e[0])
        if tag == 'case':
            case = cord(e[1]); cur = {}
        elif tag == 'oc':
            S, (b, (one, (noself, (sccs, (code, (inl, (nary, (sure, sur)))))))) = e[1]
            cur[b] = dict(case=case, b=b, one=one, noself=noself, sccs=sccs, code=code, inl=inl, nary=nary,
                          sure=sure, sur=sur)
            rows.append(cur[b])
        elif tag == 'dz':
            S, (b, (zn, _)) = e[1]
            cur[b]['zneed'] = zn
        elif tag == 'oe':
            ents = {x[0]: x[1] for x in lst(e[1])}
            for b, r in cur.items():
                r['fin'] = ents.get(b)
    y = lambda v: 'yes' if v == 0 else 'NO'
    print('# case bell(mug): one-bell no-self-call | sccs entry | code entry holds the nomm of +inlined | '
          'inl.cache holds it | b missing in nary, sure after the run | nary.cache need after the case is the '
          "straight's | sure.cache after the case is sur")
    tot = [0] * 8; n1 = 0
    for r in rows:
        o = r['one'] == 0 and r['noself'] == 0
        fin = r.get('fin')
        nd = fin is not None and fin[0] == r.get('zneed')
        su = fin is not None and fin[1] == (0, r['sur'])
        cols = [r['sccs'] == 0, r['code'] == 0, r['inl'] == 0, r['nary'] == 0, r['sure'] == 0, nd, su]
        print('%-4s %10d  %s | %s' % (r['case'], r['b'], 'one' if o else 'scc',
                                      ' | '.join('yes' if c else 'NO' for c in cols)))
        if o:
            n1 += 1
            for i, c in enumerate(cols):
                tot[i] += c
    print('# %d %%done compiles, %d of a one-bell SCC with no self call; of those: sccs %d, code %d, inl %d, '
          'nary missing %d, sure missing %d, need read %d, sure read %d'
          % (len(rows), n1, tot[0], tot[1], tot[2], tot[3], tot[4], tot[5], tot[6]))
    sys.exit(0)

if sys.argv[1] in ('--lean', '--tally'):
    evs = records(sys.argv[2])
    if sys.argv[1] == '--tally':
        case = None; tal = {}; tot = {}; mode = None
        want = sys.argv[3] if len(sys.argv) > 3 else 'must'
        for e in evs:
            tag = cord(e[0])
            if tag == 'case':
                case = cord(e[1])
            elif tag == 'rm':
                mode = cord(e[1])
            elif tag == 'rs' and mode == want:
                c0, g = e[1]
                k = '%s/%s' % (cord(c0) if c0 > 20 else 'n%d' % c0, cord(g))
                tot[k] = tot.get(k, 0) + 1
                tal.setdefault(k, set()).add(case)
        for k in sorted(tot, key=lambda k: -tot[k]):
            print('%-8s %6d  %s' % (k, tot[k], ' '.join(sorted(tal[k]))))
        sys.exit(0)
    recs = collect(evs)
    if '--flag' in sys.argv:
        print('import lemmas.Ska.SccLoopRealData\n')
        print('/-! Generated by `tools/hoon/sccreal.py --lean OUT --flag` from the dump of `sccreal.py OUT --flag`:')
        print('    the `%done` compiles of the cases of `FLAG` (soft calls with tries, on both sides of `+soft-free`).')
        print('    The records are `RealData.DoneRec`. -/\n')
        print('namespace Formalization.SkaModel.SccLoop.FlagData\n')
        print('open Formalization.SkaModel.SccLoop.RealData\n')
    elif '--reg' in sys.argv and '--ns' in sys.argv:
        # track X9: `--ns NAME` the records of another registered run (e.g. `--reg soft`) in the
        # namespace NAME, with the structure `RegRec` of `SccLoopHintRegData.lean`
        RNS = sys.argv[sys.argv.index('--ns') + 1]
        print('import lemmas.Ska.SccLoopHintRegData\n')
        print('/-! Generated by `tools/hoon/sccreal.py --lean OUT.txt --hint --reg --ns %s` from the dump of' % RNS)
        print('    `sccreal.py OUT --hint --one --reg SET` (track X9): the `%done` compiles of another set of the')
        print('    REGISTERED corpus (the boot poke of hoon.hoon, the gates of SET poked through their arm, then every')
        print('    other key of the code table as a poke\'s root, cases `k0`, `k1`, ..), and the code table after the')
        print('    last case.  The records are `HintRegData.RegRec`. -/\n')
        print('namespace Formalization.SkaModel.SccLoop.%s\n' % RNS)
        print('open Formalization.SkaModel.SccLoop.RealData')
        print('open Formalization.SkaModel.SccLoop.HintRegData (RegRec)\n')
        # (relink of 2026-12-15: the cases `kb3`, `kb4` of the set `never` have up to 9,980 blocks on the compiler
        # of 005da1b5, 2,686 before, and the list literal of their blocks passes the default depth)
        print('set_option maxRecDepth 100000\n')
    elif '--reg' in sys.argv:
        print('import lemmas.Ska.SccLoopRealData\n')
        print('/-! Generated by `tools/hoon/sccreal.py --lean OUT.txt --hint --reg` from the dump of')
        print('    `sccreal.py OUT --hint --one --reg SET` (track X7): the `%done` compiles of the REGISTERED corpus')
        print('    (`regport.py`, X3\'s `regcorpus.py`: the boot poke of hoon.hoon, then gates poked through their')
        print('    arm, so `call.cole` holds the rings of hoon.hoon\'s registered arms; then every other key of the')
        print('    code table compiled as a poke\'s root, cases `k0`, `k1`, ..), and the code table after the last')
        print('    case.  The records are `RealData.DoneRec`; `RegRec` adds the rings of `call.cole`: of')
        print('    the bell, and `[bell ring]` of each member and outside callee of the record that has one. -/\n')
        print('namespace Formalization.SkaModel.SccLoop.HintRegData\n')
        print('open Formalization.SkaModel.SccLoop.RealData\n')
        print('/-- A record with its rings: `rin` is `(unit ring)` of the bell, `rings` the `[bell ring]` of')
        print('the members and of the outside callees (those of `out`) that have a ring. -/')
        print('structure RegRec where\n  d : DoneRec\n  rin : String\n  rings : List String\n')
    elif '--hint' in sys.argv:
        print('import lemmas.Ska.SccLoopRealData\n')
        print('/-! Generated by `tools/hoon/sccreal.py --lean tools/hoon/scchintdump.txt --hint` from the dump of')
        print('    `sccreal.py OUT --hint`: the `%done` compiles of the cases of `HINT` (n-ary SCC members whose nomm')
        print('    holds hints that `+run` keeps: `%spot`, `%mean`, `%12`; finding F3, track I8), and the code')
        print('    table after the last case (`[bell nomm pure]`, for `+sound-far` and `+mean-konst`).')
        print('    The records are `RealData.DoneRec`. -/\n')
        print('namespace Formalization.SkaModel.SccLoop.HintData\n')
        print('open Formalization.SkaModel.SccLoop.RealData\n')
    elif '--extra' in sys.argv:
        print('import lemmas.Ska.SccLoopRealData\n')
        print('/-! Generated by `tools/hoon/sccreal.py --lean OUT --extra` from the dump of `sccreal.py OUT --extra`:')
        print('    the `%done` compiles of the 8 extra cases (a constant atom, or one that `%4` / `%5` / `%3` make,')
        print('    at a soft block where the callee needs a cell).  The records are `RealData.DoneRec`. -/\n')
        print('namespace Formalization.SkaModel.SccLoop.MedeData\n')
        print('open Formalization.SkaModel.SccLoop.RealData\n')
    else:
        # no model imported (track MOD, 2026-12-17): a check that imports any model can import the data
        print('-- no import: the records are strings and numbers, read by the checks (track MOD, 2026-12-17)\n')
        print('/-! Generated by `tools/hoon/sccreal.py --lean` from the dump of `tools/hoon/sccreal.py`')
        print('    (the `%done` compiles of `member` in the instrumented `+compile-scc-in`).  Nouns are')
        print('    strings read by `SccLoopRealCheck.nounOfStr`: atoms in decimal, cells `[h t]`. -/\n')
        print('namespace Formalization.SkaModel.SccLoop.RealData\n')
        print('/-- One `%done` compile: the case, the bell\'s mug, `less.b`, the nomm, `laz`, the `ord` of')
        print('`+shape-collapse`, `ned-final`, `need-new`, the raw `sur`, `o`, no soft call, the members')
        print('`[bell need sure pure jet]` (the views), the callees outside `[bell need sure pure jet]`')
        print('(only those the nomm calls), the previous entry (`~` or `[~ need]`), `need-pessimized`,')
        print('the soft map after the run (`~(tap by soft.gen)`, each `[o soft-call]`), the soft map after')
        print('`+coerce-lazy` in `finish` (`csoft`), the straight of `(finish ~)`: need, `n-args`, the blocks')
        print('`~(tap by blocks)` (each `[o blob]`). -/')
        print('structure DoneRec where\n  cs : String\n  b : Nat\n  less : String\n  nomm : String\n  laz : String')
        print('  ord : String\n  nedf : String\n  nn : String\n  sur : String\n  o : Nat\n  nosoft : Bool')
        print('  mem : List String\n  out : List String\n  prev : String\n  np : String')
        print('  soft : List String := []\n  csoft : List String := []\n  zneed : String := "0"')
        print('  znargs : Nat := 0\n  zblocks : List String := []\n')
    names = []
    for i, r in enumerate(recs):
        nm = 'r%d' % i; names.append(nm)
        putrec(nm, r)
    print('def recs : List DoneRec := [%s]\n' % ', '.join(names))
    if '--reg' in sys.argv:
        for i, r in enumerate(recs):
            cal = callees(r['nomm'], [])
            rs = [(x[0], u) for x, u in zip(r['mem'], r['memr'])]
            rs += [(x[0], u) for x, u in zip(r['out'], r['outr']) if x[0] in cal]
            print('def g%d : RegRec where\n  d := r%d\n  rin := "%s"' % (i, i, ns(r['rin'])))
            print('  rings := [%s]\n' % ', '.join('"%s"' % ns((k, u[1])) for k, u in rs if u != 0))
        print('def regs : List RegRec := [%s]\n' % ', '.join('g%d' % i for i in range(len(recs))))
    if '--hint' in sys.argv:
        tab = {}
        for e in evs:
            if cord(e[0]) == 'code':
                for (k, v) in lst(e[1]):
                    tab[k] = v
        print('/-- `[bell nomm pure]` of every entry of the code table after the last case. -/')
        print('def codes : List String := [%s]\n' % ', '.join('"%s"' % ns((k, v)) for k, v in tab.items()))
    print('end Formalization.SkaModel.SccLoop.%s' % (
        sys.argv[sys.argv.index('--ns') + 1] if '--reg' in sys.argv and '--ns' in sys.argv else
        'HintRegData' if '--reg' in sys.argv else
                                                     'HintData' if '--hint' in sys.argv else 'FlagData' if '--flag' in sys.argv else
                                                     'MedeData' if '--extra' in sys.argv else 'RealData'))
    sys.exit(0)

EXTRA = r'''
=/  cases=(list [nam=@tas gat=*])
  :~  :-  %w14  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %w15  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s ~>(%xx 5), k.s -.j.s))))
      :-  %w17  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y)))
        --
      :-  %w18  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n [5 x])))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.-.y (a .+(m) +.-.y)))
        --
      :-  %w19  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s +.j.s] $(i.s .+(i.s), j.s 5, k.s [+.j.s -.j.s]))))
      :-  %w20  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s .+(i.s), k.s -.j.s))))
      :-  %w21  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s .=(i.s 3), k.s -.j.s))))
      :-  %w22  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s .?(k.s), k.s -.j.s))))
  ==
'''
FLAG = r'''
=/  cases=(list [nam=@tas gat=*])
  :~  :-  %f6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %f8  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) -.j.s [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))))
      :-  %f19  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) +.j.s $(i.s .+(i.s), j.s 6, k.s -.j.s))))
      :-  %h1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.+.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %h2  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) -.j.s [0 $(i.s .+(i.s), j.s .+(i.s), k.s -.j.s)]))))
      :-  %h3  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) [-.j.s +.j.s] [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))))
      :-  %h4  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s [+.j.s 3]))))
      :-  %h6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s ~, k.s -.j.s))))
      :-  %h7  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %p1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s +.k.s, k.s +.k.s))))
      :-  %p3  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s +.k.s] $(i.s .+(i.s), j.s +.k.s, k.s +.k.s))))
      :-  %p5  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.-.j.s -.k.s] $(i.s .+(i.s), j.s [+.k.s 5], k.s +.k.s))))
      :-  %p6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s -.j.s, k.s -.j.s))))
      :-  %q1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s 0) 0 $(i.s .+(i.s), j.s +.k.s, k.s +.k.s)))))
      :-  %q3  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s 0) 0 $(i.s .+(i.s), j.s +.j.s, k.s +.j.s)))))
      :-  %q6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s -.k.s) 0 $(i.s .+(i.s), j.s 5, k.s 5)))))
      :-  %g1  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n x x)))
            ++  b  |=([m=@ y=* z=*] ?:(.=(m 0) [-.y -.z] (a .+(m) +.y)))
        --
      :-  %g2  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n [x x])))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) [-.-.y -.+.y] (a .+(m) +.-.y)))
        --
      :-  %g3  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5 5)))
            ++  b  |=([m=@ y=* z=*] ?:(.=(m 0) [-.y -.z] (a .+(m) +.y)))
        --
      :-  %g5  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y [1 (a .+(m) +.y)]))
        --
      :-  %p2  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] (b n x)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %p7  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x +.w] (b n x)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %p8  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] (b n x)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y [0 (a .+(m) +.y +.y)]))
        --
      :-  %q5  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %q7  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) 5 5)))
        --
      :-  %q8  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y [0 (a .+(m) +.y +.y)]))
        --
      :-  %q9  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x +.w] ?:(.=(-.x +.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %q10  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.-.x -.w] ?:(.=(-.-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %q11  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) -.y -.y)))
        --
  ==
'''
# Hinted n-ary members (track I8, 2026-12-01, finding F3): the loop of `w14` (EXTRA) under hints
# that `+run` keeps.  `hs1`: `!:` (%spot, a dynamic hint with a constant clue, at every node);
# `hs2`: the two-member SCC of `w17` under `!:`; `hm1`: `~|  %boom` (%mean with a constant clue:
# a %11, the trap is not deferred); `hm2`: `~_` of a constant trap (the nomm %mean, +mean-konst
# gives the product: %hcp / %hce); `hy1`: a scry (%12); `hm3`: `~_` of a trap that reads the
# sample (the nomm %mean with NO constant: the deferred %mean, %hmp / %hme, not modelled); `ho1`:
# under `!:` a gate that calls another gate once, no loop (one-bell SCCs with no self call).
# Track I9: `hm4`, `hm5`, `hm6`: the deferred %mean whose trap's arm takes a noun of unknown shape
# apart, from the sample (no try: the parts come as arguments); `hm7`, `hm8`: from the product of a
# call (the %mean branch of +soft-emit: tries, the trap pushed whole where a part is missing);
# `ho2`, `ho3`: with NO hint a gate that calls another gate once, the callee a gate around a loop
# (one-bell SCCs with no self call whose nomm holds a direct call).
HINT = r"""
=/  cases=(list [nam=@tas gat=*])
  :~  :-  %hs1  =>  ~  !:  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %hs2  =>  ~  !:  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y)))
        --
      :-  %hm1  =>  ~  |=(s=[i=@ j=* k=*] |-(~|(%boom ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %hm2  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[98 111]] ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %hy1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s .^(* /cx/foo)] $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %hm3  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[i.s]] ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %ho1  =>  ~  !:  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) x [x n]))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) y (a .+(m) y)))
        --
      :-  %hm4  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[-.j.s]] ?:(.=(i.s 9) k.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %hm5  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[-.j.s +<.k.s]] ?:(.=(i.s 9) k.s $(i.s .+(i.s), j.s k.s, k.s [5 j.s])))))
      :-  %hm6  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[->.j.s i.s]] ?:(.=(i.s 9) [j.s -.j.s] $(i.s .+(i.s), j.s [k.s 5])))))
      :-  %ho2  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] |-(?:(.=(n 9) x $(n .+(n)))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) y (a .+(m) y)))
        --
      :-  %ho3  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] |-(?:(.=(n 9) -.x $(n .+(n), x [x n]))))
            ++  b  |=([m=@ y=*] [(a m y) m])
        --
      :-  %hm7  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) j.s =/(x $(i.s .+(i.s)) ~_([%leaf ~[-.x]] [x i.s])))))
      :-  %hm8  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) j.s =/(x $(i.s .+(i.s)) ~_([%leaf ~[-.x +<.x]] [x x])))))
  ==
"""
# The pessimized finish at a bell with a RING (track I7, 2026-12-01): `r4-9` and `r5-57` of
# pessfinal.py as %fast-registered gates (`~%  %rt  ~  ~` on the core, `~/` on each gate).  The
# formula holds the core's construction, so the analysis walks the hints, registers the cores and
# `call.cole` gets the bells of the gates: `+coerce-soft` then falls to the subject version by
# %jsf, and the members call one another by ring.  [%rg ..] prints the registrations and the
# size of `call.cole` after the poke.
FASTCK = r'''
=/  cases=(list [nam=@tas fol=*])
  :~  :-  %fast-r4-9
      =>  *[[* *] [* *]]
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %rt  ~  ~
        |%
        ++  p  ~/  %p  |=(s=[[a=* b=*] [c=* d=*]] [[?:(.=(-.s +.s) (p [[c.s a.s] [b.s c.s]]) (p [[c.s a.s] +.s])) ?:(.=(0 (p [[c.s a.s] [b.s c.s]])) ?:(.=(a.s 0) +.s -.a.s) (p [+.s [a.s b.s]]))] (p [[a.s c.s] [a.s c.s]])])
        --
      (p:cor [[-<.s ->.s] [+<.s +>.s]])
      :-  %fast-r5-57
      =>  *[[* *] [* *]]
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %ru  ~  ~
        |%
        ++  p  ~/  %p  |=(s=[[a=* b=*] [c=* d=*]] [?:(.=(a.s c.s) (p [[a.s d.s] [d.s a.s]]) -.a.s) ?:(.=(0 (q [[a.s b.s] [a.s c.s]])) ?:(.=(s 0) (p [[a.s b.s] [b.s d.s]]) (q [[d.s a.s] [d.s b.s]])) ?:(.=(0 (p [[a.s d.s] [a.s d.s]])) (q [[d.s c.s] [b.s c.s]]) (q [[d.s b.s] [c.s b.s]])))])
        ++  q  ~/  %q  |=(s=[[a=* b=*] [c=* d=*]] [[(p [[c.s a.s] [d.s b.s]]) (p [[c.s d.s] [d.s a.s]])] [[(q [[b.s a.s] [a.s d.s]]) a.s] (p [[a.s d.s] [b.s a.s]])]])
        --
      (p:cor [[-<.s ->.s] [+<.s +>.s]])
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
~&  ^-(* [%rg (turn new |=([pax=path tem=sock clue=*] pax)) ~(wyt by call.cole.jets.long-ska.state)])
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''
tally = '--tally-lib' in sys.argv
shape = '--shape-lib' in sys.argv
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
src = open(os.path.join(W, 'desk/lib/nock-compilation.hoon')).read().split('\n')
a = src.index('++  compile-scc-in')


def ins(anchor, lines, after=True, lo=None, hi=None):
    lo = a if lo is None else lo
    hi = src.index('++  bake-need') if hi is None else hi
    k = [i for i in range(lo, hi) if src[i] == anchor]
    assert len(k) == 1, anchor
    i = k[0] + 1 if after else k[0]
    src[i:i] = lines


# the members of `ream` whose +coerce-soft is dumped (mugs of their bells, two of the eight of
# pessreal.txt): the one whose bell is small (no try: the pessimized need is wider only where
# the code reads nothing) and one with tries (seven blocks).  A bell holds the parser: 6 million
# cells as a tree for the first, 313 billion for the second, 183 thousand as a DAG
PESS_REAL = [136055873, 84246344]


def ins_cs(straight, only=None, drop=False):
    """In finish, around +coerce-soft: [%cs ..] (at the bells with the mugs `only`, when given),
    and with `straight` [%dq ..].  The jam is printed in words of 1024 bits (+rip 10): the
    printer of one atom of a megabyte takes minutes.  With `drop` also [%cd ..]: the same record
    for a call of the arm on the same sample with `mode.gen` set to %drop (no compile reaches
    that: `finish` returns before, unless `done`, and the final pass runs in %run)."""
    k = [i for i in range(a, src.index('++  bake-need')) if src[i] == '      =^  coerced=next-resolved  gen']
    assert len(k) == 1 and src[k[0] + 1] == '        (~(coerce-soft comp gen) u.pessimized res)'
    assert src[k[0] + 3] == '      (~(to-straight comp gen) coerced)'
    src[k[0]:k[0] + 4] = [
        '      =/  gen-was  gen',
        '      =^  coerced=next-resolved  gen',
        '        (~(coerce-soft comp gen) u.pessimized res)',
        '      ~?  ' + ('&' if only is None else '(lien `(list @)`~[%s] |=(m=@ =(m (mug b))))' % ' '.join('{:,}'.format(m).replace(',', '.') for m in only)),
        '        ^-  *',
        '        :^  %cs  (mug scc)  (mug b)',
        '        %+  rip  10',
        '        %-  jam  ^-  *',
        '        :*  b  u.pessimized  ned.bak  o  re-gen.gen-was  bo-gen.gen-was',
        '            (~(get by call.cole.jets.long-ska) b)',
        '            coerced  re-gen.gen  bo-gen.gen',
        '            (skim ~(tap by blocks.gen) |=([k=@uwoo v=blob] (gte k bo-gen.gen-was)))',
        '        ==',
        '      ::',
    ] + ([
        '      ~&  ^-  *',
        '          :^  %cd  (mug scc)  (mug b)',
        '          %+  rip  10',
        '          %-  jam  ^-  *',
        '          =/  gen-d  gen-was(mode %drop)',
        '          =/  d  (~(coerce-soft comp gen-d) u.pessimized res)',
        '          :*  b  u.pessimized  ned.bak  o  re-gen.gen-was  bo-gen.gen-was',
        '              (~(get by call.cole.jets.long-ska) b)',
        '              -.d  re-gen.+.d  bo-gen.+.d',
        '              (skim ~(tap by blocks.+.d) |=([k=@uwoo v=blob] (gte k bo-gen.gen-was)))',
        '          ==',
    ] if drop else []) + ([
        '      =/  z  (~(to-straight comp gen) coerced)',
        '      ~&  ^-(* [%dq (mug scc) (mug b) b u.pessimized need.z n-args.z ~(tap by blocks.z)])',
        '      z',
    ] if straight else ['      (~(to-straight comp gen) coerced)'])


if '--pess-real' in sys.argv:
    ins_cs(False, PESS_REAL)
    open(os.path.join(out, 'lib.hoon'), 'w').write('\n'.join(src))
    open(os.path.join(out, 'ck.hoon'), 'w').write(r'''=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  [8 [1 ream] [9 2 [10 [6 [0 7]] [0 2]]]]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
~(wyt by nary.cache.state)
''')
    sys.exit(0)

ENT = [
    '                :*  k',
    '                    ?^  s=(~(get by map-local) k)  need.u.s',
    '                    (~(gut by top) k [%none ~])',
    '                    (~(gut by sure.cache.gen) k [%none ~])',
    '                    ?~(e=(~(get by code.long-ska) k) | pure.u.e)',
    '                    (~(has by call.cole.jets.long-ska) k)',
    '                ==',
]
ins('      [[(need-to-ordered ned.bak) laz ned-final bak o sur] gen]', [
    '      ~&  ^-  *',
    '          :*  %dn  (mug scc)  (mug b)  less.b  nomm  laz',
    '              (shape-collapse laz cape.less.b)',
    '              ned-final  (need-to-ordered ned.bak)  sur  o  =(~ soft.gen)',
    '              %+  turn  ~(tap in scc)',
    '              |=  k=bell',
] + ENT + [
    '              %+  turn  ~(tap by nary.cache.gen)',
    '              |=  [k=bell s=straight]',
    '              :*  k  need.s',
    '                  (~(gut by sure.cache.gen) k [%none ~])',
    '                  ?~(e=(~(get by code.long-ska) k) | pure.u.e)',
    '                  (~(has by call.cole.jets.long-ska) k)',
    '              ==',
    '          ==',
], after=False)
ins('      [[(need-to-ordered ned.bak) laz ned-final bak o sur] gen]', [
    '      ~&  ^-(* [%ds (mug scc) (mug b) ~(tap by soft.gen)])',
], after=False)
if '--reg' in sys.argv:
    # track X7: the rings of call.cole, in the order of the lists of %dn (the same maps, no write
    # between the two prints)
    ins('      [[(need-to-ordered ned.bak) laz ned-final bak o sur] gen]', [
        '      ~&  ^-  *',
        '          :*  %dr  (mug scc)  (mug b)  (~(get by call.cole.jets.long-ska) b)',
        '              (turn ~(tap in scc) |=(k=bell (~(get by call.cole.jets.long-ska) k)))',
        '              %+  turn  ~(tap by nary.cache.gen)',
        '              |=([k=bell s=straight] (~(get by call.cole.jets.long-ska) k))',
        '          ==',
    ], after=False)
if '--one' in sys.argv:
    # track I11: what `OneCalleeS` says of the compile and of the cache after the run (0 is yes)
    ins('      [[(need-to-ordered ned.bak) laz ned-final bak o sur] gen]', [
        '      ~&  ^-  *',
        '          :*  %oc  (mug scc)  (mug b)',
        '              ?=([* ~ ~] scc)',
        '              !(~(has in (~(gut by calls.long-ska) b ~)) b)',
        '              =((~(get by sccs.cache.gen) b) `scc)',
        '              =(nomm nomm:(~(got by code.long-ska) b))',
        '              =((~(get by inl.cache.gen) b) `nomm)',
        '              !(~(has by nary.cache.gen) b)',
        '              !(~(has by sure.cache.gen) b)',
        '              sur',
        '          ==',
    ], after=False)
ins('    ?~  s-previous=(~(get by map-local) b)', [
    '    ~&  ^-  *',
    '        ?.  done  ~',
    '        =/  sp  (~(get by map-local) b)',
    '        :*  %dp  (mug scc)  (mug b)',
    '            ?~(sp ~ `need.u.sp)',
    '            ?~(sp need-new (msg-need-ord need-new need.u.sp cape.less.b))',
    '        ==',
], after=False)
# inside finish: the soft map and the blocks after +coerce-lazy, the blocks after +soft-done,
# and the straight of (finish ~)
ins('      =.  gen  ~(soft-done comp gen)', [
    '      ~&  ^-(* [%dc (mug scc) (mug b) ~(tap by soft.gen) (mug blocks.gen) ~(wyt by blocks.gen)])',
], after=False)
ins('      =.  gen  ~(soft-done comp gen)', [
    '      ~&  ^-(* [%dd (mug scc) (mug b) (mug blocks.gen) ~(wyt by blocks.gen)])',
])
k = [i for i in range(a, src.index('++  bake-need'))
     if src[i] == '      ?~  pessimized  (~(to-straight comp gen) res)']
assert len(k) == 1
src[k[0]:k[0] + 1] = [
    '      ?~  pessimized',
    '        =/  z  (~(to-straight comp gen) res)',
    '        ~&  ^-(* [%dz (mug scc) (mug b) need.z n-args.z ~(tap by blocks.z)])',
    '        z',
]
ins('      [m c(nary (~(uni by nary.c) m))]', [
    '      ~&  ^-  *',
    '          [%fin (mug scc) (turn ~(tap by m) |=([b=bell s=straight] [(mug b) need.s]))]',
], after=False)
if tally:
    # each entry of +run-shape: the case of the nomm (%2 split into direct and indirect, the
    # autocons %cons, a hint by its kind) and the kind of the goal, printed before its ?-
    r0 = src.index('  ++  run-shape')
    k = next(i for i in range(r0, len(src)) if src[i] == '    ?-    nomm')
    src[k:k] = ['    ~&  ^-  *',
                '        :+  %rs',
                '          ?+  nomm  ?@(-.nomm -.nomm %cons)',
                '            [%2 *]   ?~(info.nomm %ind %dir)',
                '            [%11 *]  ?@(p.nomm %hs %hd)',
                '          ==',
                '        -.goal']
    ins('    =/  comp  (comp scc long-ska jets-hot map-local top b)',
        ['    ~&  ^-(* [%rm mode])'], after=False)
if shape:
    # the sweeps' compiles (README Gaps 21.18): in the ?.  done branch the laze of +run-shape,
    # collapsed, shape, sur, id-gen and sofs after the run, the views (jet as +run-shape reads
    # it), the outside callees; at the product prev, np, moved, chg, was, keep and sur
    SHJ = '                    ?=(^ (biff (~(get by call.cole.jets.long-ska) k) ~(get by jets-hot)))'
    ins('        [shape *need-lazy *need *baked `@uwoo`0 (sure-of sure.l cape.less.b)]', [
        '        ~&  ^-  *',
        '            :*  %sm  (mug scc)  (mug b)  mode  b  nomm  l',
        '                ?:(?=(%must mode) (laze-collapse l cape.less.b) (laze-may l cape.less.b))',
        '                shape  (sure-of sure.l cape.less.b)  id-gen.gen  ~(tap in sofs.gen)',
        '                %+  turn  ~(tap in scc)',
        '                |=  k=bell',
    ] + ENT[:-2] + [SHJ, '                ==',
        '                %+  turn  ~(tap by nary.cache.gen)',
        '                |=  [k=bell s=straight]',
        '                :*  k  need.s',
        '                    (~(gut by sure.cache.gen) k [%none ~])',
        '                    ?~(e=(~(get by code.long-ska) k) | pure.u.e)',
        SHJ,
        '                ==',
        '            ==',
    ], after=False)
    ins('    ?~  s-previous=(~(get by map-local) b)', [
        '    ~&  ^-  *',
        '        ?:  done  ~',
        '        =/  sp  (~(get by map-local) b)',
        '        =/  np  ?~(sp need-new (msg-need-ord need-new need.u.sp cape.less.b))',
        '        :*  %sp  (mug scc)  (mug b)  mode  keep  was  sur  moved',
        '            ?~(sp ~ `need.u.sp)  np',
        '            ?~  sp',
        '              ?|  moved  !?=([%none ~] need-new)',
        '                  !?=([%none ~] (~(gut by top) b [%none ~]))',
        '              ==',
        '            |(moved !=(np need.u.sp))',
        '        ==',
    ], after=False)
if '--flag' in sys.argv:
    # which side of +soft-free each soft call with tries takes
    k = [i for i in range(len(src)) if src[i] == '    ?.  (soft-free o last.s def)  +:(flag(gen gen) fail)']
    assert len(k) == 1
    src[k[0]:k[0]] = ['    ~&  ^-(* [%sf o (soft-free o last.s def) (lent tries)])']
if '--pess' in sys.argv:
    ins_cs(True)
if '--pess-fast' in sys.argv:
    ins_cs(True, drop=True)
    # the rings: ~(tap by call.cole.jets.long-ska), each [bell ring], before every %done compile
    ins('      ~&  ^-(* [%ds (mug scc) (mug b) ~(tap by soft.gen)])', [
        '      ~&  ^-(* [%co (mug scc) (mug b) (rip 10 (jam ~(tap by call.cole.jets.long-ska)))])',
    ], after=False)
HOT_RING = '[/dec/one/k135 2]'
HOT_NEED = '[%both [%none ~] [%both [%this ~] [%none ~]]]'
HOT_POKE = '=?  ..poke  =(%boot nam.i.cases)  +:(poke [%jets ~[[' + HOT_RING + ' ' + HOT_NEED + ']]])\n'
if '--hot' in sys.argv:
    # track X14: a HOT jet callee.  The driver (--reg) pokes [%jets ..] after the boot, with a driver for
    # the ring of `dec` (HOT_RING, need HOT_NEED: the sample whole); a hot callee is never compiled
    # (+callee-need answers need.u.j), so it has no nary.cache entry: here the lists of the outside callees
    # of %dn, %dr and %sm put every bell of call.cole whose ring is in jets-hot FIRST, as an entry whose
    # straight's need is need.u.j (what +callee-need reads first), before the keys of nary.cache.
    # Without --hot every output is as before.
    HOTL = ('(weld (murn ~(tap by call.cole.jets.long-ska) |=([k=bell r=ring] ?~(j=(~(get by jets-hot) r) ~ '
            '`[k =/(z *straight z(need need.u.j))]))) ~(tap by nary.cache.gen))')
    k = [i for i in range(len(src)) if src[i].strip() == '%+  turn  ~(tap by nary.cache.gen)']
    assert len(k) == 1 + ('--reg' in sys.argv) + shape, k
    for i in k:
        src[i] = src[i].replace('~(tap by nary.cache.gen)', HOTL)
open(os.path.join(out, 'lib.hoon'), 'w').write('\n'.join(src))

if '--pess-fast' in sys.argv:
    open(os.path.join(out, 'ck.hoon'), 'w').write(FASTCK)
    sys.exit(0)

if '--pess' in sys.argv:
    sys.path.insert(0, D)
    import sccfall
    pf = open(os.path.join(D, 'pessfinal.py')).read()
    # --falls (track S6): the `pess0` gates of softrun.py whose fall is live (track S5)
    FALLS = '''u4-8
++  p  |=(s=[[a=* b=*] [c=* d=*]] [-.a.s (p [[d.s a.s] [a.s b.s]])])

u5-41
++  p  |=(s=[[a=* b=*] [c=* d=*]] [?:(.=(-.s 0) ?:(.=(-.s 0) (p [[a.s c.s] [b.s d.s]]) -.s) ?:(.=(+.s 0) +.c.s -.a.s)) [?:(.=(0 (p [[b.s c.s] [a.s b.s]])) s -.s) (q [[b.s c.s] [d.s b.s]])]])
++  q  |=(s=[[a=* b=*] [c=* d=*]] (p [[a.s c.s] [c.s b.s]]))
'''
    open(os.path.join(out, 'cases.txt'), 'w').write(
        FALLS if '--falls' in sys.argv else re.search(r"CASES = '''(.*?)'''", pf, re.S).group(1))
    open(os.path.join(out, 'ck.hoon'), 'w').write(sccfall.driver(sccfall.readcases(os.path.join(out, 'cases.txt'))))
    sys.exit(0)

cs = open(os.path.join(D, 'sccloop.py')).read()
CASES = re.search(r"CASES = r'''(.*?)'''", cs, re.S).group(1)
if '--extra' in sys.argv:
    # the 5 cases of medesoft.hoon (a constant at a soft block where the callee needs a cell:
    # +mede asks through +crash-need) and 3 more, where %4, %5, %3 make that atom
    # (+collapse-lazy-atom asks through +crash-need); then --lean ... --extra
    CASES = EXTRA
if '--flag' in sys.argv:
    CASES = FLAG
if '--hint' in sys.argv:
    CASES = HINT
ck = CASES + r'''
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
if '--hint' in sys.argv:
    # the code table after the last case: [bell nomm pure] of every entry (for +sound-far, +mean-konst)
    assert ck.count('?~  cases  0\n') == 1
    ck = ck.replace('?~  cases  0\n', '?~  cases\n  ~&  ^-  *\n      :-  %code\n      %+  turn  ~(tap by code.long-ska.state)\n'
                    '      |=([k=bell v=code-entry] [k nomm.v pure.v])\n  0\n')
if '--one' in sys.argv:
    assert ck.count('$(cases t.cases)\n') == 1
    ck = ck.replace('$(cases t.cases)\n', '~&  ^-  *\n    :-  %oe\n    %+  turn  ~(tap by nary.cache.state)\n'
                    '    |=([k=bell s=straight] [(mug k) need.s (~(get by sure.cache.state) k)])\n$(cases t.cases)\n')
if shape:
    # the code table after each case: [bell nomm pure] of every entry (for +sound-far, +hinted)
    ck = ck.replace('$(cases t.cases)\n', '~&  ^-  *\n    :-  %code\n    %+  turn  ~(tap by code.long-ska.state)\n'
                    '    |=([k=bell v=code-entry] [k nomm.v pure.v])\n$(cases t.cases)\n')
if '--reg' in sys.argv:
    # track X7: the registered corpus (regport.py, read only) in place of the cases, poked by
    # +poke %full, the caches emptied before each case as above; the prints after each case and
    # after the last are those of ck.  The boot is ANALYSED only (+ska-poke: it registers
    # hoon.hoon's layers in call.cole and fills the code table), not compiled: the nomm of its
    # root quotes hoon.hoon's batteries, and the print of its %dn record does not end; for the
    # same reason the code entries the boot made are left out of [%code ..].  After the last
    # case, every OTHER key of the code table is compiled as +compiled-mono compiles a poke's
    # root (+scc-of, then +compile-unary: +compile-scc-in on its SCC and the whole-subject run,
    # which compiles a callee that +inlined put in, a miss, by +callee-compiled), the caches
    # emptied before each, as a case named k0, k1, ..: the record `table` of the gate asks of
    # the callees of EVERY key (onecall.hoon's sweep), the pokes compile those of the roots only
    sys.path.insert(0, D)
    import regport
    names = regport.names_of(sys.argv[sys.argv.index('--reg') + 1])
    regport.write_lib(out, os.path.join(out, 'lib.hoon'))
    m = re.search(r'\?~  cases(.*?)\n~&  \^-\(\* \[%case nam\.i\.cases\]\)\n', ck, re.S)
    t = re.search(r'\$\(cases t\.cases\)\n', ck)
    after = ck[ck.index('=^  raw=straight  cache.state  (compiled-mono func scc)\n') +
               len('=^  raw=straight  cache.state  (compiled-mono func scc)\n'):t.start()]
    fin = m.group(1)
    if '--hint' in sys.argv:
        old_c = '      %+  turn  ~(tap by code.long-ska.state)\n      |=([k=bell v=code-entry] [k nomm.v pure.v])\n'
        assert fin.count(old_c) == 1
        fin = fin.replace(old_c, '      %+  murn  ~(tap by code.long-ska.state)\n'
                          '      |=([k=bell v=code-entry] ?:((~(has in x6boot) k) ~ `[k nomm.v pure.v]))\n')
    clr = '=.  nary.cache.state  ~\n=.  mono.cache.state  ~\n=.  sure.cache.state  ~\n=.  inl.cache.state  ~\n'
    sweep = ('\n  =/  ks=(list bell)\n    (skip ~(tap in ~(key by code.long-ska.state)) |=(k=bell (~(has in x6boot) k)))\n'
             '  =|  i=@ud\n  |-  ^-  @\n  ?~  ks' + fin + '\n  ~&  ^-(* [%case (cat 3 \'k\' (scot %ud i))])\n' + clr +
             '  =^  sc=(set bell)  sccs.cache.state  (scc-of i.ks calls.long-ska.state sccs.cache.state)\n'
             '  =/  r  (mule |.((compiled-mono i.ks sc)))\n  ~?  ?=(%| -.r)  [%x7crash i]\n'
             '  =?  cache.state  ?=(%& -.r)  +.p.r\n' + after + '  $(ks t.ks, i +(i))')
    if '--no-keys' in sys.argv:
        # track X14: the cases only, without the driver's sweep of the other keys (k0, k1, ..): the records
        # of the cases are those of the run with the sweep (it comes after the last case); for the set
        # `mean`, whose key sweep (the closure of `mug`) is too large for --hint-dump.  The sweep's code is
        # kept with an empty list of keys (sweepaudit.py --prep finds its prints as before)
        ks = ('\n  =/  ks=(list bell)\n    (skip ~(tap in ~(key by code.long-ska.state)) '
              '|=(k=bell (~(has in x6boot) k)))\n')
        assert sweep.count(ks) == 1
        sweep = sweep.replace(ks, '\n  =/  ks=(list bell)  ~\n')
    drv = ('=/  cases  x6tagged\n=|  x6boot=(set bell)\n|-  ^-  @\n?~  cases' + sweep +
           '\n~&  ^-(* [%case nam.i.cases])\n'
           '=.  nary.cache.state  ~\n=.  mono.cache.state  ~\n=.  sure.cache.state  ~\n=.  inl.cache.state  ~\n'
           '=^  p  ..poke\n  ?.  =(%boot nam.i.cases)  (poke [%full sub.i.cases fol.i.cases])\n'
           '  =^  r  long-ska.state\n    (ska-poke [&+sub.i.cases fol.i.cases] long-ska.state ~(key by jets-hot.state))\n'
           '  [~ ..poke]\n=?  x6boot  =(%boot nam.i.cases)  ~(key by code.long-ska.state)\n'
           + (HOT_POKE if '--hot' in sys.argv else '')
           + after + '$(cases t.cases)\n')
    open(os.path.join(out, 'test.hoon'), 'w').write(regport.prelude(names) + drv)
    sys.exit(0)
open(os.path.join(out, 'ck.hoon'), 'w').write(ck)
