#!/usr/bin/env python3
# usage (track M, 2026-12-01; the model `tabLim` of lemmas/Ska/TabModel.lean and the check
# checks/Ska/TabModelCheck.lean):
#   tabdump.py OUTDIR                 writes OUTDIR/lib.hoon (the library with two prints in `member`)
#                                     and OUTDIR/ck.hoon (the driver)
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 1800 > OUT.txt
#   tabdump.py --dump OUT.txt > tools/hoon/tabdump.txt      (one record per line, the first of the
#                                                            two evaluations of runhoon.sh)
#   tabdump.py --hist tools/hoon/tabdump.txt                (history A against history B, no Lean)
#   tabdump.py --lean tools/hoon/tabdump.txt > lemmas/Ska/TabModelData.lean   (MANIFEST row `tabdata`)
# EVERY mode loads a dump or the library: run it through heavy.sh.
#
# Track X7 (2026-12-04), the REGISTERED corpus:
#   tabdump.py --reg SET OUTDIR       OUTDIR/lib.hoon also gets regport.py's tag at the head of
#                                     +ska-poke, and OUTDIR/reg.hoon is the driver of the cases of
#                                     `regport.py --set SET` (X3's regcorpus.py): the boot of hoon.hoon
#                                     is ANALYSED once (+ska-poke: call.cole gets the rings of its
#                                     registered layers), and every gate case starts from THAT state,
#                                     is poked through its arm by +ska-poke and then compiled as in
#                                     `ONE`; the keys the boot made are left out of the table (the
#                                     root quotes hoon.hoon's batteries), so `code` is the case's keys
#   heavy.sh 4G env RUNHOON_LIB=OUTDIR/lib.hoon runhoonreg.sh OUTDIR/reg.hoon 900 > OUT.txt
#   tabdump.py --dump OUT.txt > tools/hoon/regtabdump.txt
#   tabdump.py --lean tools/hoon/regtabdump.txt --reg > lemmas/Ska/TabModelRegData.lean
#                                     (MANIFEST row `tabregdata`; namespace TabRegData, the structures
#                                     of TabModelData)
#
# Track M2 (2026-12-01), the wider corpus:
#   tabdump.py --seq OUTDIR           writes OUTDIR/seq1.hoon, seq2.hoon: RUNS OF 6 POKES on one state
#                                     (see `SEQ` below); dumps tools/hoon/tabseq1.txt, tabseq2.txt
#   tabdump.py --ream OUTDIR          writes OUTDIR/ream.hoon: `ream` of hoon.hoon, the compiler alone
#                                     (see `REAM` below; its dump, 2.8 MB, is not kept)
#   tabdump.py --hist DUMP..          also across pokes: history B at an old key, before and after
#   tabdump.py --leanseq tools/hoon/tabseq1.txt tools/hoon/tabseq2.txt > lemmas/Ska/TabModelSeqData.lean
#                                     (MANIFEST row `tabseq`)
# Every OUTDIR also gets lib-assert.hoon: lib.hoon with `shape-check` DEFINED, which switches on the
# compiler's two debug asserts of `member` (lines 3552 to 3561 and 3603 to 3610).  A run with it as
# RUNHOON_LIB crashes with %shape-mismatch or %shape-moved where an assert fails, and otherwise
# prints what the run with lib.hoon prints.
#
# WHAT THE COMPILER ENDS WITH, PER TABLE.  Every case starts from the state the core is built
# with (`long-ska` and every cache empty), runs `+ska-poke` on the case's formula at an unknown
# subject, and then compiles EVERY key of `code.long-ska` in two histories:
#   A  `+compiled-mono` of the root (as `%full` does), then `+compiled-nary` of every key, in
#      `~(tap in ~(key by code))` order;
#   B  from cold caches again, `+compiled-nary` of every key in the REVERSE order (no
#      `+compiled-mono`).
# Printed, as raw nouns (a bell is printed whole once, in %code; elsewhere its mug):
#   [%case nam]
#   [%code (list [mug bell nomm pure (list mug)])]     every entry of `code`, with `calls` of the key
#   [%sccs (list [mug (list mug) (list mug)])]         per key: ~(tap in scc) of its `+scc-of` and
#                                                      ~(tap in (~(int in calls) scc)) (its `kids`)
#   [%cole (list mug)]                                 the keys of `call.cole`
#   [%hist %a] / [%hist %b]                            before the compiles of a history
#   [%to mug ord]                                      in `member` on %done: `+shape-collapse` of `laz`
#   [%tp mug need-new sur prev np]                     in `member` on %done, at the product: `need-new`,
#                                                      the `sur` put, the entry found (`~` or `[~ need]`)
#                                                      and `need-pessimized` (`need-new` with no entry)
#   [%inl h (list [mug nomm])]                         `inl.cache` after history h
#   [%nary h (list [mug need])]                        the needs of `nary.cache` after history h
#   [%sure h (list [mug need])]                        `sure.cache` after history h
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(os.path.join(D, '..', '..', '..'))
sys.path.insert(0, D)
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


def lines(path):
    """The records of a runhoon.sh output, one string each; the first of the two evaluations."""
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
    assert h and ls[:h] == ls[h:], 'the two evaluations differ'
    return ls[:h]


def cases(path):
    """Per case a dict: code, sccs, cole, and per history to, tp, inl, nary, sure (and inm, the mugs
    of `inl.cache`, where printed).  A case of a sequence also has seq (group, run), i (the poke's
    index in the run), old, hot; its code, sccs and inl hold the NEW keys only."""
    out = []; cur = None; hist = None
    for l in open(path).read().split('\n'):
        if not l.strip():
            continue
        e = parse(l)
        tag = cord(e[0])
        if tag == 'case':
            cur = dict(a=dict(to=[], tp=[]), b=dict(to=[], tp=[])); out.append(cur); hist = None
            if isinstance(e[1], tuple):
                nam, (c, i) = e[1]
                cur.update(nam='%s%d.%d' % (cord(nam), c, i), seq=(cord(nam), c), i=i)
            else:
                cur.update(nam=cord(e[1]), seq=None)
        elif tag == 'old':
            cur['old'] = (e[1] == 0)
        elif tag in ('hot', 'size'):
            cur[tag] = e[1]
        elif tag == 'code':
            cur['code'] = [(m, (b, (nm, (pu, lst(cs))))) for (m, (b, (nm, (pu, cs)))) in lst(e[1])]
        elif tag == 'sccs':
            cur['sccs'] = [(m, lst(s), lst(k)) for (m, (s, k)) in lst(e[1])]
        elif tag == 'cole':
            cur['cole'] = lst(e[1])
        elif tag == 'hist':
            hist = cord(e[1])
        elif tag == 'to':
            cur[hist]['to'].append((e[1][0], e[1][1]))
        elif tag == 'tp':
            m, (nn, (sur, (prev, np))) = e[1]
            cur[hist]['tp'].append((m, nn, sur, prev, np))
        elif tag in ('inl', 'nary', 'sure', 'inm'):
            cur[cord(e[1][0])][tag] = [(m, v) for (m, v) in lst(e[1][1])]
        else:
            raise Exception(tag)
    return out


if len(sys.argv) > 1 and sys.argv[1] == '--dump':
    for l in lines(sys.argv[2]):
        print(l)
    sys.exit(0)

def states(cs):
    """Per case the WHOLE table.  For a case of a sequence the keys of the cases before it in its run
    come first, in the order they appeared; `inl` of a key is the nomm printed when the key was new
    (its mug is printed, and compared, at every later poke: `inm`)."""
    out = []; acc = None
    for c in cs:
        st = dict(c)
        if c['seq'] is None:
            st.update(first=True, nold=0)
        else:
            if c['i'] == 0:
                acc = dict(code=[], sccs=[], a={}, b={})
            assert c['old'], 'FINDING: an old code entry, `calls` or SCC changed at ' + c['nam']
            st.update(first=(c['i'] == 0), nold=len(acc['sccs']))
            acc['code'] = acc['code'] + c['code']; acc['sccs'] = acc['sccs'] + c['sccs']
            st.update(code=acc['code'], sccs=acc['sccs'])
            for h in 'ab':
                acc[h] = dict(acc[h]); acc[h].update(dict(c[h]['inl']))
                st[h] = dict(c[h]); st[h]['inl'] = sorted(acc[h].items())
        st['keys'] = [m for (m, s, k) in st['sccs']]
        assert len(set(st['keys'])) == len(st['keys']), 'mug collision in ' + c['nam']
        out.append(st)
    return out


def histcheck(sts):
    """History A against history B at every state, and history B at the old keys of a state against
    the state before it in its run.  Returns the two lists of differences and the counts."""
    bad = []; moved = []; n = dict(keys=0, a=0, b=0, pes=0, multi=0, ent=0, entmoved=0, oldpairs=0, runs=0, end=0)
    prev = None
    for i, st in enumerate(sts):
        keys = st['keys']; A = st['a']; B = st['b']
        n['keys'] += len(keys); n['a'] += len(A['tp']); n['b'] += len(B['tp'])
        n['runs'] += st['first']
        if i + 1 == len(sts) or sts[i + 1]['first']:
            n['end'] += len(keys)
        inl = 'inm' if 'inm' in A else 'inl'
        for f in ('nary', 'sure', inl):
            if sorted(A[f]) != sorted(B[f]):
                bad.append((st['nam'], f))
        for h in (A, B):
            assert sorted(m for (m, _) in h['nary']) == sorted(keys), st['nam']
        da = dict((x[0], x[1:]) for x in A['tp']); db = dict((x[0], x[1:]) for x in B['tp'])
        assert sorted(db) == sorted(keys), 'history B compiles every key: ' + st['nam']
        if any(db[m] != v for m, v in da.items()) or (st['seq'] is None and da != db):
            bad.append((st['nam'], 'tp'))
        ta = dict(A['to']); tb = dict(B['to'])
        if any(tb[m] != v for m, v in ta.items()) or (st['seq'] is None and ta != tb):
            bad.append((st['nam'], 'to'))
        n['pes'] += sum(1 for (m, nn, sur, pv, np) in B['tp'] if pv != 0 and np != nn)
        n['ent'] += sum(1 for (m, nn, sur, pv, np) in B['tp'] if pv != 0)
        n['entmoved'] += sum(1 for (m, nn, sur, pv, np) in B['tp'] if pv != 0 and pv != (0, np))
        n['multi'] += sum(1 for (m, s, k) in st['sccs'] if len(s) > 1)
        if not st['first']:
            old = prev['keys']
            assert keys[:len(old)] == old
            n['oldpairs'] += len(old)
            for f, d0, d1 in (('nary', dict(prev['b']['nary']), dict(B['nary'])),
                              ('sure', dict(prev['b']['sure']), dict(B['sure'])),
                              (inl, dict(prev['b'][inl]), dict(B[inl])),
                              ('tp', dict((x[0], x[1:]) for x in prev['b']['tp']), db),
                              ('to', dict(prev['b']['to']), tb)):
                for m in old:
                    if d0.get(m) != d1.get(m):
                        moved.append((st['nam'], f, m))
        prev = st
    return bad, moved, n


if len(sys.argv) > 1 and sys.argv[1] == '--hist':
    sts = states([c for p in sys.argv[2:] for c in cases(p)])
    bad, moved, n = histcheck(sts)
    print('cases %d, keys %d, %%done compiles A %d B %d, pessimized members %d, keys in SCCs of two or more %d'
          % (len(sts), n['keys'], n['a'], n['b'], n['pes'], n['multi']))
    print('differences between the histories: %s' % (bad if bad else 'none'))
    if n['runs'] != len(sts):
        print('runs %d, keys at the ends of the runs %d, (old key, poke) pairs %d' % (n['runs'], n['end'], n['oldpairs']))
        print('differences at an old key across a poke (history B): %s' % (moved if moved else 'none'))
    print('%%done compiles of history B that find an entry: %d; `need-pessimized` is not that entry in %d of them'
          % (n['ent'], n['entmoved']))
    sys.exit(0)

KEYREC = ('/-- One key: the bell, the nomm of its code entry, `pure`, `calls` (indices), `~(tap in scc)` and\n'
          '`kids` (indices), a ring in `call.cole`, and the compiler\'s final data. -/\n'
          'structure KeyRec where\n  bell : String\n  nomm : String\n  pure : Bool\n  calls : List Nat\n  scc : List Nat\n'
          '  kids : List Nat\n  ring : Bool\n  inl : String\n  need : String\n  sure : String\n  ord : String\n  pes : String\n\n'
          'structure CaseRec where\n  nam : String\n  keys : List KeyRec\n')


def caserec(nmc, c, h):
    """The Lean `CaseRec` named `nmc` of a state `c` (the whole table), at the data of its history `h`."""
    idx = dict((m, i) for i, (m, _) in enumerate(c['code']))
    sc = dict((m, (s, k)) for (m, s, k) in c['sccs'])
    h = c[h]
    inl = dict(h['inl']); nary = dict(h['nary']); sure = dict(h['sure']); to = dict(h['to'])
    tp = dict((m, (nn, sur, prev, np)) for (m, nn, sur, prev, np) in h['tp'])
    ks = []
    for (m, (b, (nm, (pu, cl)))) in c['code']:
        nn, sur, prev, np = tp[m]
        pes = (0, np) if (prev != 0 and np != nn) else 0
        s, k = sc[m]
        ks.append('    ⟨"%s", "%s", %s, %s, %s, %s, %s,\n     "%s", "%s", "%s", "%s", "%s"⟩' % (
            ns(b), ns(nm), 'true' if pu == 0 else 'false', [idx[x] for x in cl], [idx[x] for x in s],
            [idx[x] for x in k], 'true' if m in c['cole'] else 'false',
            ns(inl[m]), ns(nary[m]), ns(sure.get(m, (1701736302, 0))), ns(to[m]), ns(pes)))
    return 'def %s : CaseRec where\n  nam := "%s"\n  keys := [\n%s]\n' % (nmc, c['nam'], ',\n'.join(ks))


if len(sys.argv) > 1 and sys.argv[1] == '--lean' and '--reg' in sys.argv:
    # `--ns NAME` (track X10): the namespace `...SccLoop.NAME` in place of `TabRegData` (another set of
    # the registered corpus beside the committed one); without it the output is unchanged
    nsname = sys.argv[sys.argv.index('--ns') + 1] if '--ns' in sys.argv else 'TabRegData'
    cs = cases(sys.argv[2])
    print('import lemmas.Ska.TabModelData\n')
    print('/-! Generated by `tools/hoon/tabdump.py --lean tools/hoon/regtabdump.txt --reg` (MANIFEST row')
    print('    `tabregdata`) from the dump of `tabdump.py --reg SET OUT` (track X7): the cases of the REGISTERED')
    print('    corpus (`regport.py`: the boot of hoon.hoon analysed, so `call.cole` holds the rings of its')
    print('    registered layers; each gate poked through its arm from that state), each with the records of')
    print('    `TabModelData` (the keys the boot made left out). -/\n')
    print('namespace Formalization.SkaModel.SccLoop.%s\n' % nsname)
    print('open Formalization.SkaModel.SccLoop.TabData\n')
    names = []
    for ci, c in enumerate(cs):
        nmc = 'c%d' % ci; names.append(nmc)
        print(caserec(nmc, c, 'a'))
    print('def cases : List CaseRec := [%s]\n' % ', '.join(names))
    print('end Formalization.SkaModel.SccLoop.%s' % nsname)
    sys.exit(0)

if len(sys.argv) > 1 and sys.argv[1] == '--lean':
    cs = cases(sys.argv[2])
    print('/-! Generated by `tools/hoon/tabdump.py --lean tools/hoon/tabdump.txt` (MANIFEST row `tabdata`) from the')
    print('    dump of `tabdump.py OUT` (track M): per case the whole code table after `+ska-poke`, the SCC and')
    print('    the `kids` of every key, and what the compiler ends with at every key after history A: the need of')
    print('    its `nary.cache` entry, its `sure.cache` entry, its `inl.cache` nomm, the `ord` of')
    print('    `+shape-collapse` in its `%done` compile and the pessimized need (`~` when `finish` got `~`).')
    print('    Nouns are strings read by `SccLoopRealCheck.nounOfStr`; a bell is its index in `code`. -/\n')
    print('namespace Formalization.SkaModel.SccLoop.TabData\n')
    print(KEYREC)
    names = []
    for ci, c in enumerate(cs):
        nmc = 'c%d' % ci; names.append(nmc)
        print(caserec(nmc, c, 'a'))
    print('def cases : List CaseRec := [%s]\n' % ', '.join(names))
    print('end Formalization.SkaModel.SccLoop.TabData')
    sys.exit(0)

if len(sys.argv) > 1 and sys.argv[1] == '--leanseq':
    sts = states([c for p in sys.argv[2:] for c in cases(p)])
    bad, moved, n = histcheck(sts)
    assert not bad and not moved, ('FINDING', bad, moved)
    print('import lemmas.Ska.TabModelData\n')
    print('/-! Generated by `tools/hoon/tabdump.py --leanseq tools/hoon/tabseq1.txt tools/hoon/tabseq2.txt` (MANIFEST')
    print('    row `tabseq`) from the dumps of `tabdump.py --seq OUT` (track M): runs of up to 6 pokes in a row on')
    print('    one state.  Per run ONE record: the code table after the last poke, its keys in the order the pokes')
    print('    added them, with what the compiler ends with at every key from cold caches (history B), and the')
    print('    sizes of the table after the pokes: the table after a poke is a PREFIX of the keys.  The generator')
    print('    refuses to write this file unless, on the compiler, every old code entry, `calls` and SCC is')
    print('    unchanged by every poke, the two histories agree at every state, and the data of an old key is')
    print('    the same after every later poke (`tabdump.py --hist`). -/\n')
    print('namespace Formalization.SkaModel.SccLoop.TabData\n')
    names = []
    for i, st in enumerate(sts):
        if st['first']:
            cuts = []
        if st['nold'] != len(st['keys']) or st['first']:
            cuts.append(len(st['keys']))
        if i + 1 == len(sts) or sts[i + 1]['first']:
            nmc = 'q%d' % len(names); names.append((nmc, cuts))
            st = dict(st); st['nam'] = '%s%d' % st['seq']
            print(caserec(nmc, st, 'b'))
    print('/-- The runs: the last table, and the sizes of the table after the pokes that added a key. -/')
    print('def seqs : List (CaseRec × List Nat) := [%s]\n' % ', '.join('(%s, %s)' % x for x in names))
    print('end Formalization.SkaModel.SccLoop.TabData')
    sys.exit(0)

# ---- the instrumented library and the driver


def grab(path, name, raw=True):
    t = open(os.path.join(D, path)).read()
    q = "r'''" if raw else "'''"
    m = re.search(name + r' = r?(\'\'\'|""")(.*?)(\'\'\'|""")', t, re.S)
    assert m, name
    return m.group(2)


def relist(text, name):
    """A text `=/  cases=(list ..)  :~ .. ==`, cut after its list, bound to `name`."""
    k = text.index('=/  cases=')
    t = text[k:]
    j = t.index('\n  ==\n') + len('\n  ==\n')
    t = t[:j]
    assert t.count('=/  cases=') == 1
    return t.replace('=/  cases=', '=/  %s=' % name)


import sccfall
kind = 'one'
if sys.argv[1] in ('--seq', '--ream'):
    kind = sys.argv[1][2:]; del sys.argv[1]
REG = None
if sys.argv[1] == '--reg':
    kind = 'reg'; REG = sys.argv[2]; del sys.argv[1:3]
assert len(sys.argv) == 2 and not sys.argv[1].startswith('-'), 'usage: see the header'
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
src = open(os.path.join(W, 'desk/lib/nock-compilation.hoon')).read().split('\n')
a = src.index('++  compile-scc-in'); z = src.index('++  bake-need')


def ins(anchor, new):
    k = [i for i in range(a, z) if src[i] == anchor]
    assert len(k) == 1, anchor
    src[k[0]:k[0]] = new


ins('      [[(need-to-ordered ned.bak) laz ned-final bak o sur] gen]', [
    '      ~&  ^-(* [%to (mug b) (shape-collapse laz cape.less.b)])',
])
ins('    ?~  s-previous=(~(get by map-local) b)', [
    '    ~&  ^-  *',
    '        ?.  done  ~',
    '        =/  sp  (~(get by map-local) b)',
    '        :*  %tp  (mug b)  need-new  sur',
    '            ?~(sp ~ `need.u.sp)',
    '            ?~(sp need-new (msg-need-ord-kept need-new need.u.sp cape.less.b))',
    '        ==',
])
open(os.path.join(out, 'lib.hoon'), 'w').write('\n'.join(src))
# the same library with the check `NN` (track M4): a need or a shape that holds a cell of two
# `%none` or a `%both` of two `%none` is PRINTED, and the run goes on.  Checked are the two arms that
# merge sure needs, at their inputs (`+copy-need-make-ops` as `+copy-lazy` of `+run` calls it, tag
# `%copy`; `+uni-need-ord` as `+laze-copy` of `+run-shape` calls it, tag `%laze`), and every arm that
# builds a cell or a `%both` WITHOUT `+cons-need`, at its inputs and its product: `+msg-need-ord`
# (`%msg`), `+msg-need-ord-kept` (`%kept`), `+need-to-ordered` (`%ordered`), `+fork-need` (`%fork`),
# `+coerce-ord` (`%coerce`), `+coerce-soft` (`%csoft`), `+need-ord-alloc-regs` (`%alloc`; the arm
# itself crashes with `?<` before it builds one), `+rewrite-input` of `+to-straight` (`%rewrite`),
# `+sure-require-look` (`%look`).  A record is
#   [%nn-violation tag in=? out=? inputs.. product]      (`in`: the inputs pass; `out`: the product)
# `lib-nn-count.hoon` also prints `%nn-<tag>` at EVERY check (to count them, and to see that every
# site is reached).
def nnlib(count):
    s = list(src)

    def at(line, frm=0):
        k = [i for i in range(frm, len(s)) if s[i] == line]
        assert k, line
        if frm == 0:
            assert len(k) == 1, line
        return k[0]

    def chk(ind, tag, ins_, outs, rec):
        """The lines of one check: `ins_` / `outs` are lists of (ord?, expr)."""
        t_in = '&(%s)' % ' '.join('(nn-raw %s %s)' % (o, e) for o, e in ins_) if ins_ else '&'
        t_out = '&(%s)' % ' '.join('(nn-raw %s %s)' % (o, e) for o, e in outs) if outs else '&'
        ls = []
        if count:
            ls.append(ind + '~&  %%nn-%s' % tag)
        ls += [ind + '~?  !&(%s %s)' % (t_in, t_out),
               ind + '  ^-(* [%%nn-violation %%%s %s %s %s])' % (tag, t_in, t_out, rec)]
        return ls

    k = at('++  uni-need-ord')
    s[k:k] = [
        '++  nn-raw',
        '  |=  [ord=? n=*]',
        '  ^-  ?',
        '  ?@  n  &',
        '  ?:  =(n [%none ~])  &',
        '  ?:  =(-.n %this)  &',
        '  =/  ht=*  ?^(-.n n ?:(ord +.n +>.n))',
        '  ?@  ht  |',
        '  ?&  !&(=(-.ht [%none ~]) =(+.ht [%none ~]))',
        '      $(n -.ht)',
        '      $(n +.ht)',
        '  ==',
        '::',
    ]
    # the two arms that merge sure needs, at their inputs
    k = at('      (copy-need-make-ops ned.sure.first ned.sure.second)')
    assert s[k - 1] == '    =^  [ned=need ops=(list pole)]  gen'
    s[k - 1:k - 1] = chk('    ', 'copy', [('|', 'ned.sure.first'), ('|', 'ned.sure.second')], [],
                         'ned.sure.first ned.sure.second')
    k = at('    :+  :-  (uni-need-ord ned.sure.first ned.sure.second)')
    s[k:k] = chk('    ', 'laze', [('&', 'ned.sure.first'), ('&', 'ned.sure.second')], [],
                 'ned.sure.first ned.sure.second')

    def wrap(arm, after, ind, tag, typ, ins_, outs, rec):
        """After the cast `after` of the arm: `=;  out=typ  <check>  out`."""
        k = at(after, at(arm))
        s[k + 1:k + 1] = [ind + '=;  out=%s' % typ] + chk(ind + '  ', tag, ins_, outs, rec) + [ind + '  out']

    wrap('++  msg-need-ord', '  ^-  need-ordered', '  ', 'msg', 'need-ordered',
         [('&', 'a'), ('&', 'b')], [('&', 'out')], 'a b less out')
    wrap('++  msg-need-ord-kept', '  ^-  need-ordered', '  ', 'kept', 'need-ordered',
         [('&', 'new'), ('&', 'old')], [('&', 'out')], 'new old less out')
    wrap('++  need-to-ordered', '  ^-  need-ordered', '  ', 'ordered', 'need-ordered',
         [('|', 'ned')], [('&', 'out')], 'ned out')
    wrap('  ++  fork-need', '    ^-  [[need need] _gen]', '    ', 'fork', '[[need need] _gen]',
         [('|', 'ned')], [('|', '-<.out'), ('|', '->.out')], 'ned -.out')
    wrap('  ++  need-ord-alloc-regs', '    ^-  [need _gen]', '    ', 'alloc', '[need _gen]',
         [('&', 'ord')], [('|', '-.out')], 'ord -.out')
    wrap('    ++  rewrite-input', '      ^-  [need-ordered _gen]', '      ', 'rewrite', '[need-ordered _gen]',
         [('|', 'ned')], [('&', '-.out')], 'ned -.out')
    wrap('  ++  sure-require-look', '    ^-  [need _gen]', '    ', 'look', '[need _gen]',
         [('|', 'ned.sur')], [('|', '-.out')], 'ned.sur -.out')
    # `+coerce-ord`: the need of its product
    k = at('    =;  [ned=need gen1=_gen]  [[%next [[ned ~] ~ ~] [~ then.nex]] gen1]')
    s[k:k + 1] = (['    =;  [ned=need gen1=_gen]'] +
                  chk('      ', 'coerce', [('&', 'need-pessimized'), ('|', 'ned.nex')], [('|', 'ned')],
                      'need-pessimized ned.nex ned') +
                  ['      [[%next [[ned ~] ~ ~] [~ then.nex]] gen1]'])
    # `+coerce-soft`
    k = at('    ?:  |(?=(~ req) dropping)  [[%next [[ned ~] ~ ~] [~ then.nex]] gen]')
    s[k:k] = chk('    ', 'csoft', [('&', 'need-pessimized'), ('|', 'ned.nex')], [('|', 'ned')],
                 'need-pessimized ned.nex ned')
    return '\n'.join(s)


open(os.path.join(out, 'lib-nn.hoon'), 'w').write(nnlib(False))
open(os.path.join(out, 'lib-nn-count.hoon'), 'w').write(nnlib(True))
# the same library with the compiler's two debug asserts of `member` switched on (`!@  shape-check`:
# the first branch is taken while `shape-check` is NOT defined): `%shape-mismatch` (`+run-shape`,
# `+laze-collapse`, `+bake-need-ord` against `need-new` on %done) and `%shape-moved`
# (`need-pessimized` against the entry found on %done)
k = [i for i in range(len(src)) if src[i] == ':: =/  shape-check  ~']
assert len(k) == 1
src[k[0]] = '=/  shape-check  ~'
open(os.path.join(out, 'lib-assert.hoon'), 'w').write('\n'.join(src))

pf = open(os.path.join(D, 'pessfinal.py')).read()
open(os.path.join(out, 'pess.txt'), 'w').write(re.search(r"CASES = '''(.*?)'''", pf, re.S).group(1))
pess = sccfall.driver(sccfall.readcases(os.path.join(out, 'pess.txt')))
G1 = '[8 [1 gat] [9 2 [10 [6 [0 7]] [0 2]]]]'
G4 = '[8 [1 gat] [9 2 [10 [6 [[0 12] [0 13]] [[0 14] [0 15]]] [0 2]]]]'
GROUPS = '\n'.join([
    relist(grab('sccloop.py', 'CASES'), 'ca'),
    relist(grab('sccreal.py', 'EXTRA'), 'cb'),
    relist(grab('sccreal.py', 'FLAG'), 'cc'),
    relist(grab('sccreal.py', 'HINT'), 'cd'),
    relist(pess, 'ce'),
    relist(grab('sccreal.py', 'FASTCK').replace('(list [nam=@tas fol=*])', '(list [nam=@tas gat=*])'), 'cf'),
])

ONE = r'''
=/  cases=(list [nam=@tas fol=*])
  ;:  weld
    (turn ca |=([nam=@tas gat=*] [nam G1]))
    (turn cb |=([nam=@tas gat=*] [nam G1]))
    (turn cc |=([nam=@tas gat=*] [nam G1]))
    (turn cd |=([nam=@tas gat=*] [nam G1]))
    (turn ce |=([nam=@tas gat=*] [nam G4]))
    (turn cf |=([nam=@tas gat=*] [nam gat]))
  ==
=/  st0  state
|-  ^-  @
?~  cases  0
~&  ^-(* [%case nam.i.cases])
=.  state  st0
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=/  code  code.long-ska.state
=/  calls  calls.long-ska.state
=/  keys=(list bell)  ~(tap in ~(key by code))
~&  ^-  *
    :-  %code
    %+  turn  ~(tap by code)
    |=  [k=bell v=code-entry]
    [(mug k) k nomm.v pure.v (turn ~(tap in (~(gut by calls) k ~)) mug)]
~&  ^-  *
    :-  %sccs
    %+  turn  keys
    |=  k=bell
    =/  s=(set bell)  -:(scc-of k calls ~)
    :+  (mug k)  (turn ~(tap in s) mug)
    (turn ~(tap in (~(int in (~(gut by calls) k ~)) s)) mug)
~&  ^-(* [%cole (turn ~(tap by call.cole.jets.long-ska.state) |=([k=bell r=*] (mug k)))])
=/  st1  state
::  history A
~&  ^-(* [%hist %a])
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
=.  state
  =/  ks  keys
  |-  ^+  state
  ?~  ks  state
  =^  s=(set bell)  sccs.cache.state  (scc-of i.ks calls sccs.cache.state)
  =^  x=straight  cache.state  (compiled-nary i.ks s)
  $(ks t.ks)
~&  ^-(* [%inl %a (turn ~(tap by inl.cache.state) |=([k=bell n=nomm] [(mug k) n]))])
~&  ^-(* [%nary %a (turn ~(tap by nary.cache.state) |=([k=bell s=straight] [(mug k) need.s]))])
~&  ^-(* [%sure %a (turn ~(tap by sure.cache.state) |=([k=bell n=need-ordered] [(mug k) n]))])
::  history B
=.  state  st1
~&  ^-(* [%hist %b])
=.  state
  =/  ks  (flop keys)
  |-  ^+  state
  ?~  ks  state
  =^  s=(set bell)  sccs.cache.state  (scc-of i.ks calls sccs.cache.state)
  =^  x=straight  cache.state  (compiled-nary i.ks s)
  $(ks t.ks)
~&  ^-(* [%inl %b (turn ~(tap by inl.cache.state) |=([k=bell n=nomm] [(mug k) n]))])
~&  ^-(* [%nary %b (turn ~(tap by nary.cache.state) |=([k=bell s=straight] [(mug k) need.s]))])
~&  ^-(* [%sure %b (turn ~(tap by sure.cache.state) |=([k=bell n=need-ordered] [(mug k) n]))])
$(cases t.cases)
'''

# ---- the sequences: several pokes in a row on one state
#
# Per sequence, from the state the core is built with, and per poke of it:
#   [%case nam c i]                     the i-th poke of the c-th run of 6 pokes of the group `nam`
#   [%hist %a]                          then the poke itself (a real `+poke`: %full, %fast, %jets; or,
#                                       for the formulas of the one-poke corpus, `+ska-poke` at an
#                                       unknown subject and `+compiled-mono` of the root), then
#   [%old ?]                            every code entry, `calls` and SCC of a key from before the poke
#                                       is unchanged
#   [%code ..] [%sccs ..]               as above, for the NEW keys only
#   [%cole ..]                          as above (every key of `call.cole`)
#   [%hot n]                            the size of `jets-hot`
#   then `+compiled-nary` of every key on the caches as the pokes left them (history A: warm), then
#   [%inl %a ..]                        `inl.cache` at the new keys
#   [%inm %a (list [mug mug])]          the mug of `inl.cache` at every key
#   [%nary %a ..] [%sure %a ..]         as above, every key
#   [%hist %b]                          then, from `*comp-cache` at the same table, `+compiled-nary` of
#                                       every key in the reverse order (history B: cold), and
#   [%inl %b ..] [%inm %b ..] [%nary %b ..] [%sure %b ..]
# and the caches of history A go on to the next poke.
SEQ = r'''
=/  mk
  |=  [nam=@tas l=(list [u=? x=*])]
  ^-  (list [nam=@tas c=@ud i=@ud u=? x=*])
  =|  [j=@ud out=(list [nam=@tas c=@ud i=@ud u=? x=*])]
  |-  ^+  out
  ?~  l  (flop out)
  $(l t.l, j +(j), out [[nam (div j 6) (mod j 6) i.l] out])
=/  items=(list [nam=@tas c=@ud i=@ud u=? x=*])
  ;:  weld
    (mk %st (turn so |=(o=* [| o])))
    (mk %an (turn us |=(u=$-(* *) [| [%full [[1 2] 3 4] (u adec)]])))
    (mk %ca (turn ca |=([nam=@tas gat=*] [& G1])))
    (mk %cb (turn cb |=([nam=@tas gat=*] [& G1])))
    (mk %cc (turn cc |=([nam=@tas gat=*] [& G1])))
    (mk %cd (turn cd |=([nam=@tas gat=*] [& G1])))
    (mk %ce (turn ce |=([nam=@tas gat=*] [& G4])))
    (mk %cf (turn cf |=([nam=@tas gat=*] [& gat])))
  ==
=.  items  (skim items |=([nam=@tas c=@ud i=@ud u=? x=*] PICK))
=/  start  state
|-  ^-  @
?~  items  0
=/  it  i.items
~&  ^-(* [%case nam.it c.it i.it])
=?  state  =(0 i.it)  start
=/  code0  code.long-ska.state
=/  calls0  calls.long-ska.state
~&  ^-(* [%hist %a])
=.  state
  ?.  u.it
    =^  p  ..poke  (poke x.it)
    state
  =/  fol=*  x.it
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
  =^  scc=(set bell)  sccs.cache.state
    (scc-of func calls.long-ska.state sccs.cache.state)
  =^  raw=straight  cache.state  (compiled-mono func scc)
  state
=/  code  code.long-ska.state
=/  calls  calls.long-ska.state
=/  keys=(list bell)  ~(tap in ~(key by code))
=/  new=(list bell)  (skip keys |=(k=bell (~(has by code0) k)))
~&  ^-  *
    :-  %old
    %+  levy  ~(tap by code0)
    |=  [k=bell v=code-entry]
    ?&  =((~(get by code) k) `v)
        =((~(get by calls0) k) (~(get by calls) k))
        =(-:(scc-of k calls0 ~) -:(scc-of k calls ~))
    ==
~&  ^-  *
    :-  %code
    %+  turn  new
    |=  k=bell
    =/  v=code-entry  (~(got by code) k)
    [(mug k) k nomm.v pure.v (turn ~(tap in (~(gut by calls) k ~)) mug)]
~&  ^-  *
    :-  %sccs
    %+  turn  new
    |=  k=bell
    =/  s=(set bell)  -:(scc-of k calls ~)
    :+  (mug k)  (turn ~(tap in s) mug)
    (turn ~(tap in (~(int in (~(gut by calls) k ~)) s)) mug)
~&  ^-(* [%cole (turn ~(tap by call.cole.jets.long-ska.state) |=([k=bell r=*] (mug k)))])
~&  ^-(* [%hot ~(wyt by jets-hot.state)])
=/  all
  |=  [ks=(list bell) st=_state]
  ^+  state
  =.  state  st
  |-  ^+  state
  ?~  ks  state
  =^  s=(set bell)  sccs.cache.state  (scc-of i.ks calls sccs.cache.state)
  =^  x=straight  cache.state  (compiled-nary i.ks s)
  $(ks t.ks)
=/  show
  |=  [h=@tas st=_state]
  ^-  @
  =.  state  st
  ~&  ^-(* [%inl h (turn new |=(k=bell [(mug k) (~(got by inl.cache.state) k)]))])
  ~&  ^-(* [%inm h (turn ~(tap by inl.cache.state) |=([k=bell n=nomm] [(mug k) (mug n)]))])
  ~&  ^-(* [%nary h (turn ~(tap by nary.cache.state) |=([k=bell s=straight] [(mug k) need.s]))])
  ~&  ^-(* [%sure h (turn ~(tap by sure.cache.state) |=([k=bell n=need-ordered] [(mug k) n]))])
  0
::  history A: the caches as the pokes left them
=.  state  (all keys state)
=/  za=@  (show %a state)
::  history B: cold caches, the reverse order
~&  ^-(* [%hist %b])
=/  cold  state
=.  cache.cold  *comp-cache
=/  zb=@  (show %b (all (flop keys) cold))
$(items t.items)
'''

# ---- `ream`: the compiler alone (the bells hold the whole of hoon.hoon: no bell is printed)
#   [%case %ream]
#   [%sccs ..] [%cole ..]               as above (every key)
#   [%hist %a] / [%hist %b]             as in the one-poke driver; the instrumented `member` prints
#   [%to mug ord] [%tp mug need-new sur prev np]
#   [%size keys n]                      after `+compiled-mono` of the root: the keys of `code`, the
#                                       size of `nary.cache`
#   [%inm h ..] [%nary h ..] [%sure h ..]
REAM = r'''
=/  gat=*  ream
=/  fol=*  [8 [1 gat] [9 2 [10 [6 [0 7]] [0 2]]]]
~&  ^-(* [%case %ream])
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=/  code  code.long-ska.state
=/  calls  calls.long-ska.state
=/  keys=(list bell)  ~(tap in ~(key by code))
~&  ^-  *
    :-  %sccs
    %+  turn  keys
    |=  k=bell
    =/  s=(set bell)  -:(scc-of k calls ~)
    :+  (mug k)  (turn ~(tap in s) mug)
    (turn ~(tap in (~(int in (~(gut by calls) k ~)) s)) mug)
~&  ^-(* [%cole (turn ~(tap by call.cole.jets.long-ska.state) |=([k=bell r=*] (mug k)))])
=/  all
  |=  [ks=(list bell) st=_state]
  ^+  state
  =.  state  st
  |-  ^+  state
  ?~  ks  state
  =^  s=(set bell)  sccs.cache.state  (scc-of i.ks calls sccs.cache.state)
  =^  x=straight  cache.state  (compiled-nary i.ks s)
  $(ks t.ks)
=/  show
  |=  [h=@tas st=_state]
  ^-  @
  =.  state  st
  ~&  ^-(* [%inm h (turn ~(tap by inl.cache.state) |=([k=bell n=nomm] [(mug k) (mug n)]))])
  ~&  ^-(* [%nary h (turn ~(tap by nary.cache.state) |=([k=bell s=straight] [(mug k) need.s]))])
  ~&  ^-(* [%sure h (turn ~(tap by sure.cache.state) |=([k=bell n=need-ordered] [(mug k) n]))])
  0
=/  st1  state
~&  ^-(* [%hist %a])
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
~&  ^-(* [%size (lent keys) ~(wyt by nary.cache.state)])
=/  za=@  (show %a (all keys state))
~&  ^-(* [%hist %b])
=/  zb=@  (show %b (all (flop keys) st1))
0
'''


def stable():
    """The commands of stable.hoon as ova: %f and %e are %full, %a is %fast, %j is [%jets ~]; the
    %dire commands are left out (every key is compiled after every poke here)."""
    t = open(os.path.join(D, 'stable.hoon')).read()
    a = t.index('=/  fk=*'); z = t.index('=/  erase')
    return t[a:z] + r"""=/  so=(list *)
  %+  murn  cmds
  |=  c=$%([%f s=* f=*] [%e s=* f=*] [%d k=@ m=?] [%a r=? p=(list [path sock])] [%j ~])
  ^-  (unit *)
  ?-  -.c
    %f  `[%full s.c f.c]
    %e  `[%full s.c f.c]
    %d  ~
    %a  `[%fast r.c p.c]
    %j  `[%jets ~]
  ==
"""


def answers():
    """The contexts `us` of answers.hoon, with its formulas `dec` (here `adec`), `gat`, `unk`."""
    t = open(os.path.join(D, 'answers.hoon')).read()
    a = t.index('=/  dec=*'); b = t.index('=/  ls=(list *)')
    c = t.index('=/  us=(list $-(* *))'); z = t.index('=/  vs=(list $-(* *))')
    return (t[a:b] + t[c:z]).replace('=/  dec=*', '=/  adec=*')


if kind == 'one':
    open(os.path.join(out, 'ck.hoon'), 'w').write((GROUPS + ONE).replace('G1', G1).replace('G4', G4))
elif kind == 'reg':
    # track X7: the registered corpus; the per-case text of ONE from the code table on, its code
    # table without the boot's keys
    import regport
    names = regport.names_of(REG)
    regport.write_lib(out, os.path.join(out, 'lib.hoon'))
    t = ONE[ONE.index('=/  code  code.long-ska.state\n'):]
    t = t.replace('=/  code  code.long-ska.state\n',
                  '=/  code=(map bell code-entry)\n'
                  '  %-  malt\n'
                  '  (skip ~(tap by code.long-ska.state) |=([k=bell v=code-entry] (~(has in x6boot) k)))\n', 1)
    drv = (regport.prelude(names) +
           '=/  cases  x6tagged\n'
           '=/  boot  ?>(?=(^ cases) i.cases)\n'
           '?>  =(%boot nam.boot)\n'
           '=^  bt  long-ska.state\n'
           '  (ska-poke [&+sub.boot fol.boot] long-ska.state ~(key by jets-hot.state))\n'
           '=/  x6boot=(set bell)  ~(key by code.long-ska.state)\n'
           '=/  st0  state\n'
           '=.  cases  (slag 1 cases)\n'
           '|-  ^-  @\n?~  cases  0\n~&  ^-(* [%case nam.i.cases])\n=.  state  st0\n'
           '=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state\n'
           '  (ska-poke [&+sub.i.cases fol.i.cases] long-ska.state ~(key by jets-hot.state))\n' + t)
    open(os.path.join(out, 'reg.hoon'), 'w').write(drv)
elif kind == 'seq':
    # two halves, to run side by side (runhoon.sh: at most two at a time)
    for nm, pick in (('seq1', '?=(?(%st %an) nam)'), ('seq2', '!?=(?(%st %an) nam)')):
        open(os.path.join(out, nm + '.hoon'), 'w').write(
            (stable() + answers() + GROUPS + SEQ).replace('G1', G1).replace('G4', G4).replace('PICK', pick))
else:
    open(os.path.join(out, 'ream.hoon'), 'w').write(REAM)
