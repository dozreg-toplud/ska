#!/usr/bin/env python3
# usage (track M, 2026-12-01; the model `tabLim` of lemmas/Ska/TabModel.lean and the check
# lemmas/Ska/TabModelCheck.lean):
#   tabdump.py OUTDIR                 writes OUTDIR/lib.hoon (the library with two prints in `member`)
#                                     and OUTDIR/ck.hoon (the driver)
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 1800 > OUT.txt
#   tabdump.py --dump OUT.txt > tools/hoon/tabdump.txt      (one record per line, the first of the
#                                                            two evaluations of runhoon.sh)
#   tabdump.py --hist tools/hoon/tabdump.txt                (history A against history B, no Lean)
#   tabdump.py --lean tools/hoon/tabdump.txt > lemmas/Ska/TabModelData.lean   (MANIFEST row `tabdata`)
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
    h = len(ls) // 2
    assert h and ls[:h] == ls[h:], 'the two evaluations differ'
    return ls[:h]


def cases(path):
    """Per case a dict: code, sccs, cole, and per history to, tp, inl, nary, sure."""
    out = []; cur = None; hist = None
    for l in open(path).read().split('\n'):
        if not l.strip():
            continue
        e = parse(l)
        tag = cord(e[0])
        if tag == 'case':
            cur = dict(nam=cord(e[1]), a=dict(to=[], tp=[]), b=dict(to=[], tp=[])); out.append(cur); hist = None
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
        elif tag in ('inl', 'nary', 'sure'):
            cur[cord(e[1][0])][tag] = [(m, v) for (m, v) in lst(e[1][1])]
        else:
            raise Exception(tag)
    return out


if len(sys.argv) > 1 and sys.argv[1] == '--dump':
    for l in lines(sys.argv[2]):
        print(l)
    sys.exit(0)

if len(sys.argv) > 1 and sys.argv[1] == '--hist':
    cs = cases(sys.argv[2])
    nb = 0; bad = []; ndone = [0, 0]; npes = 0; multi = 0; soft = 0
    for c in cs:
        keys = [m for (m, _) in c['code']]
        assert len(set(keys)) == len(keys), 'mug collision in ' + c['nam']
        nb += len(keys)
        for f in ('nary', 'sure', 'inl'):
            if sorted(c['a'][f]) != sorted(c['b'][f]):
                bad.append((c['nam'], f))
        for i, h in enumerate('ab'):
            ndone[i] += len(c[h]['tp'])
            assert sorted(m for (m, _) in c[h]['nary']) == sorted(keys), (c['nam'], h)
        da = dict((m, (nn, sur, prev, np)) for (m, nn, sur, prev, np) in c['a']['tp'])
        db = dict((m, (nn, sur, prev, np)) for (m, nn, sur, prev, np) in c['b']['tp'])
        if da != db:
            bad.append((c['nam'], 'tp'))
        if dict(c['a']['to']) != dict(c['b']['to']):
            bad.append((c['nam'], 'to'))
        npes += sum(1 for (m, nn, sur, prev, np) in c['a']['tp'] if prev != 0 and np != nn)
        multi += sum(1 for (m, s, k) in c['sccs'] if len(s) > 1)
    print('cases %d, keys %d, %%done compiles A %d B %d, pessimized members %d, keys in SCCs of two or more %d'
          % (len(cs), nb, ndone[0], ndone[1], npes, multi))
    print('differences between the histories: %s' % (bad if bad else 'none'))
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
    print('/-- One key: the bell, the nomm of its code entry, `pure`, `calls` (indices), `~(tap in scc)` and')
    print('`kids` (indices), a ring in `call.cole`, and the compiler\'s final data. -/')
    print('structure KeyRec where\n  bell : String\n  nomm : String\n  pure : Bool\n  calls : List Nat\n  scc : List Nat')
    print('  kids : List Nat\n  ring : Bool\n  inl : String\n  need : String\n  sure : String\n  ord : String\n  pes : String\n')
    print('structure CaseRec where\n  nam : String\n  keys : List KeyRec\n')
    names = []
    for ci, c in enumerate(cs):
        idx = dict((m, i) for i, (m, _) in enumerate(c['code']))
        sc = dict((m, (s, k)) for (m, s, k) in c['sccs'])
        h = c['a']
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
        nmc = 'c%d' % ci; names.append(nmc)
        print('def %s : CaseRec where\n  nam := "%s"\n  keys := [\n%s]\n' % (nmc, c['nam'], ',\n'.join(ks)))
    print('def cases : List CaseRec := [%s]\n' % ', '.join(names))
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

pf = open(os.path.join(D, 'pessfinal.py')).read()
open(os.path.join(out, 'pess.txt'), 'w').write(re.search(r"CASES = '''(.*?)'''", pf, re.S).group(1))
pess = sccfall.driver(sccfall.readcases(os.path.join(out, 'pess.txt')))
G1 = '[8 [1 gat] [9 2 [10 [6 [0 7]] [0 2]]]]'
G4 = '[8 [1 gat] [9 2 [10 [6 [[0 12] [0 13]] [[0 14] [0 15]]] [0 2]]]]'
ck = '\n'.join([
    relist(grab('sccloop.py', 'CASES'), 'ca'),
    relist(grab('sccreal.py', 'EXTRA'), 'cb'),
    relist(grab('sccreal.py', 'FLAG'), 'cc'),
    relist(grab('sccreal.py', 'HINT'), 'cd'),
    relist(pess, 'ce'),
    relist(grab('sccreal.py', 'FASTCK').replace('(list [nam=@tas fol=*])', '(list [nam=@tas gat=*])'), 'cf'),
]) + r'''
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
'''.replace('G1', G1).replace('G4', G4)
open(os.path.join(out, 'ck.hoon'), 'w').write(ck)
