#!/usr/bin/env python3
"""+run-shape of the real library against the model `runShape` (lemmas/Ska/RunShape.lean).

usage:
  runshapecheck.py hoon OUT.hoon         the driver (tools/hoon/runshape.hoon)
  runshapecheck.py lean DUMP OUT.lean    the #guards (lemmas/Ska/RunShapeCheck.lean)
  runshapecheck.py agree DUMP OUT.lean   step 3: runShape against runLC (lemmas/Ska/RunShapeAgree.lean)

The driver calls the gate `~(run-shape cmp gen)` of the library with its samples replaced by
raw nouns (`.*` of the gate core, the door's sample `[scc long-ska jets-hot map-local top b]`
and `gen` edited), so no library type is used on the inputs.  The environment: five bells
A..E (see ENV below) with code entries, A B C E in the SCC, D outside it with an n-ary entry;
map-local holds A and E, top holds B, sure.cache holds A and E; no jets.
Each case prints `[%rs name laze id-gen sofs]`, the sets as lists in the order of +rep:in.
"""
import random, re, sys

def cord(s):
    return int.from_bytes(s.encode(), 'little')

T_THIS, T_NONE, T_BOTH, T_MEAN, T_LAX = cord('this'), cord('none'), cord('both'), cord('mean'), cord('lax')
TAG = {T_THIS: 'this', T_NONE: 'none', T_BOTH: 'both', T_LAX: 'lax'}
HINTS_S = ['bout', 'xray', 'memo', 'fast', 'spot']     # static: bout xray are hint-static
HINTS_D = ['spot', 'slog', 'hunk', 'mean', 'memo', 'fast', 'bout', 'live']

# needs (ordered): 'none' 'this' ('both',h,t) ('pair',p,q) ('lax',h,t)
def nedN(n):
    if n == 'none': return (T_NONE, 0)
    if n == 'this': return (T_THIS, 0)
    if n[0] == 'both': return (T_BOTH, (nedN(n[1]), nedN(n[2])))
    if n[0] == 'lax': return (T_LAX, (nedN(n[1]), nedN(n[2])))
    return (nedN(n[1]), nedN(n[2]))

def nedL(n):
    if n == 'none': return 'NeedOrd.none'
    if n == 'this': return 'NeedOrd.this'
    if n[0] == 'both': return f'(NeedOrd.both {nedL(n[1])} {nedL(n[2])})'
    if n[0] == 'lax': return f'(NeedOrd.lax {nedL(n[1])} {nedL(n[2])})'
    return f'(NeedOrd.pair {nedL(n[1])} {nedL(n[2])})'

# a laze (flat, since the compiler of 2026-12-15): (ned, lok-list, ents [(o, way [(f, y)], ned, lok-list)])
def lz(ned='none', lok=(), ents=()):
    return (ned, tuple(lok), tuple((o, tuple(way), n, tuple(lk)) for o, way, n, lk in ents))

def dots(n):
    s = str(n)
    if len(s) <= 3: return s
    g = []
    while s:
        g.append(s[-3:]); s = s[:-3]
    return '.'.join(reversed(g))

def hoonN(x):
    if isinstance(x, tuple): return f'[{hoonN(x[0])} {hoonN(x[1])}]'
    return dots(x)

def lokH(lok):
    return '~' if not lok else '(silt `(list @)`~[' + ' '.join(map(dots, lok)) + '])'

def wayH(way):
    return '~' if not way else '~[' + ' '.join(f'[{dots(f)} {"&" if y else "|"}]' for f, y in way) + ']'

def lazH(l):
    ned, lok, ents = l
    es = '~' if not ents else '~[' + ' '.join(
        f'[{dots(o)} {wayH(way)} {hoonN(nedN(n))} {lokH(lk)}]' for o, way, n, lk in ents) + ']'
    return f'[[{hoonN(nedN(ned))} {lokH(lok)}] {es}]'

def lokL(lok):
    return f'(setOf [{", ".join(map(str, lok))}])'

def lazL(l):
    ned, lok, ents = l
    es = ', '.join('⟨%d, [%s], ⟨%s, %s⟩⟩' % (o, ', '.join(f'({f}, {"true" if y else "false"})' for f, y in way),
                                          nedL(n), lokL(lk)) for o, way, n, lk in ents)
    return f'(⟨⟨{nedL(ned)}, {lokL(lok)}⟩, [{es}]⟩ : Laze TSet)'

# nouns in Lean
def nounL(x):
    if isinstance(x, tuple): return f'(C {nounL(x[0])} {nounL(x[1])})'
    return f'(A {x})'

# nomms as nouns
def n0(a): return (0, a)
def n1(k): return (1, k)
# the info of a %2 is [~ bell key a] since the round of 2026-12-17: `a` is the sock the scan saw for the product
# of p (the test +cell-sound of the soft branch reads it; `sup` is gone)
DUNNO = (1, 0)
SOCKS = [DUNNO, ((1, 1), (0, 0)), (0, 5), (0, (1, 2)), ((0, 1), (1, 0)), cord('void'), (((1, 1), 1), ((0, 0), 0)),
         ((1, (0, 1)), (0, (3, 0)))]
def n2(p, q, info=None, a=DUNNO): return (2, (p, (q, 0 if info is None else (0, (info[0], (info[1], a))))))
def n3(p): return (3, p)
def n4(p): return (4, p)
def n5(p, q): return (5, (p, q))
def n6(p, q, r): return (6, (p, (q, r)))
def n7(p, q): return (7, (p, q))
def n10(a, v, q): return (10, ((a, v), q))
def n11s(t, q): return (11, (cord(t), (q, 0)))
def n11d(t, h, q): return (11, ((cord(t), h), (q, 0)))
def n12(p, q): return (12, (p, q))
def mean(p, b, q, k=None): return (T_MEAN, (p, (b, (q, (0, 0 if k is None else (0, k))))))

def capeL(c):
    if c == 0: return 'Cape.yes'
    if c == 1: return 'Cape.no'
    return f'(Cape.cell {capeL(c[0])} {capeL(c[1])})'

def bellL(b):
    (cape, data), fol = b
    return f'(⟨Sock.mk {capeL(cape)} {nounL(data)}, {nounL(fol)}⟩ : Bell)'

def sockL(s):
    if s == cord('void'): return 'Sock.void'
    return f'(Sock.mk {capeL(s[0])} {nounL(s[1])})'

def unitL(u, f):
    return 'Option.none' if u == 0 else f'(some {f(u[1])})'

def nommL(x):
    h, t = x
    if isinstance(h, tuple): return f'(Nomm.cons {nommL(h)} {nommL(t)})'
    if h == 0: return f'(Nomm.n0 {t})'
    if h == 1: return f'(Nomm.n1 {nounL(t)})'
    if h == 2:
        p, (q, info) = t
        inf = 'Option.none' if info == 0 else \
            f'(some ({bellL(info[1][0])}, {unitL(info[1][1][0], nounL)}, {sockL(info[1][1][1])}))'
        return f'(Nomm.n2 {nommL(p)} {nommL(q)} {inf})'
    if h == 3: return f'(Nomm.n3 {nommL(t)})'
    if h == 4: return f'(Nomm.n4 {nommL(t)})'
    if h == 5: return f'(Nomm.n5 {nommL(t[0])} {nommL(t[1])})'
    if h == 6: return f'(Nomm.n6 {nommL(t[0])} {nommL(t[1][0])} {nommL(t[1][1])})'
    if h == 7: return f'(Nomm.n7 {nommL(t[0])} {nommL(t[1])})'
    if h == 10: return f'(Nomm.n10 {t[0][0]} {nommL(t[0][1])} {nommL(t[1])})'
    if h == 11:
        p, (q, body) = t
        if isinstance(p, tuple): return f'(Nomm.n11d {p[0]} {nommL(p[1])} {nommL(q)} {nounL(body)})'
        return f'(Nomm.n11s {p} {nommL(q)} {nounL(body)})'
    if h == 12: return f'(Nomm.n12 {nommL(t[0])} {nommL(t[1])})'
    if h == T_MEAN:
        p, (b, (q, (body, k))) = t
        return f'(Nomm.mean {nommL(p)} {bellL(b)} {nommL(q)} {nounL(body)} {unitL(k, nounL)})'
    raise ValueError(x)

# the environment
L0 = (1, 0)
BA = (L0, (0, 2)); BB = (L0, (0, 3)); BC = (L0, (0, 6)); BD = (L0, (0, 7))
BE = (((0, 1), (5, 0)), (0, 14))
BELLS = [BA, BB, BC, BD, BE]
ENV = {  # bell: (code nomm, pure, need, sure)
    BA: (((0, 2), (0, 3)), True, ('pair', 'this', 'none'), 'this'),
    BB: ((0, 6), False, ('both', 'this', 'none'), 'none'),
    BC: ((1, 5), True, 'none', 'none'),
    BD: ((0, 1), True, 'this', 'none'),
    BE: (((0, 6), (0, 7)), False, ('pair', 'none', ('pair', 'this', 'this')), ('pair', 'none', 'this')),
}

# goals
G_THIS = lz('this')
G_PAIR = lz(('pair', 'this', 'none'))
G_LOK = lz('none', [6])
G_BOTH = lz(('both', 'this', ('pair', 'none', 'this')), [3])
# the goals with entries: the sides of a fork (entries with a way), a bound need, a soft entry (30 is in `sofs`),
# a mix with a fork inside a side, a `%lax` in the sure need and in an entry, and many entries
G_FORK = lz('none', [], [(10, [(10, True)], 'this', []), (11, [(10, False)], ('pair', 'none', 'this'), [])])
G_BOND = lz('this', [], [(20, [], ('pair', 'this', 'none'), [])])
G_SOFT = lz('none', [], [(30, [], ('pair', 'this', 'this'), []), (21, [], 'none', [7])])
G_FB = lz(('pair', 'none', 'this'), [2],
          [(12, [(12, True)], 'none', [6]), (22, [(12, True)], 'this', []), (13, [(12, False)], 'this', []),
           (23, [], ('pair', 'none', 'this'), []), (14, [(12, False), (14, True)], ('pair', 'this', 'none'), []),
           (15, [(12, False), (14, False)], 'none', [3])])
G_LAX = lz(('lax', 'this', ('pair', 'none', 'this')), [],
           [(24, [], ('lax', ('pair', 'this', 'none'), 'this'), [6])])
G_BIG = lz('none', [], [(1000 + i, [], 'this', []) for i in range(520)])
NEXTS = [G_THIS, G_PAIR, G_LOK, G_BOTH, G_FORK, G_BOND, G_SOFT, G_FB, G_LAX]
GOALS = [('done',), ('pick',)] + [('next', g) for g in NEXTS]

def goalH(g):
    if g[0] == 'done': return '[%done ~]'
    if g[0] == 'pick': return '[%pick ~]'
    return f'[%next {lazH(g[1])}]'

def goalL(g):
    if g[0] == 'done': return 'GoalS.done'
    if g[0] == 'pick': return 'GoalS.pick'
    return f'(GoalS.next {lazL(g[1])})'

def cases():
    out = []
    def add(nom, goal, sup=None, idg=100, sofs=(30,)):
        out.append((f'c{len(out):03d}', nom, goal, sup, idg, tuple(sofs)))
    leaves = [n0(0), n0(1), n0(2), n0(3), n0(6), n0(13), n1(7), n1((1, 2))]
    for nom in leaves:
        for g in GOALS: add(nom, g)
    small = [n0(2), n0(7), n1(0), (n0(2), n0(3)), n4(n0(3))]
    for g in GOALS:
        add((n0(2), n0(3)), g)
        add((n0(6), (n0(14), n1(0))), g)
        add(n7(n0(3), (n0(2), n0(1))), g)
        add(n7((n0(3), n0(2)), n0(2)), g)
        add(n3(n0(2)), g); add(n4(n0(6)), g); add(n5(n0(2), n0(3)), g); add(n12(n0(2), n0(7)), g)
        add(n10(6, n0(3), n0(1)), g); add(n10(1, n0(2), n0(3)), g); add(n10(13, n4(n0(2)), n0(6)), g)
        add(n2(n0(2), n0(3)), g)
        for b in BELLS:
            add(n2(n0(1), n0(2), (b, 0)), g)
        add(n2((n0(6), n0(7)), n1(0), (BE, 0)), g)
        add(n2(n0(7), n0(2), (BA, (0, (1, 2)))), g)
        add(n2(n0(7), n0(2), (BD, (0, 5))), g)
        for b in BELLS:
            for a in SOCKS[1:]: add(n2(n0(1), n0(2), (b, 0), a), g)
        add(n2((n0(6), n0(7)), n1(0), (BE, 0), ((1, 1), (0, 0))), g)
        add(n2(n0(7), n0(2), (BA, (0, (1, 2))), (0, 5)), g)
        add(n2(n11d('spot', n1(0), n0(6)), n0(2), (BA, 0)), g)
        add(n11s('bout', n0(6)), g); add(n11s('memo', n0(6)), g)
        add(n11d('spot', n1(0), n0(6)), g); add(n11d('memo', n1(0), n0(6)), g)
        add(n11d('fast', n0(2), n0(6)), g); add(n11d('slog', n0(7), (n0(2), n0(3))), g)
        add(mean(n0(6), BA, n0(7)), g); add(mean(n0(6), BD, n0(7), 9), g); add(mean((n0(6), n0(7)), BE, n0(2)), g)
        # %6 in each phase
        add(n6(n0(2), n0(6), n0(7)), g)
        add(n6(n0(2), (n0(6), n0(7)), (n0(6), n1(0))), g)
        add(n6(n0(2), n4(n0(6)), n4(n0(7))), g)
        add(n6(n3(n0(2)), (n0(12), n0(13)), (n0(13), n0(12))), g)
        add(n6(n11d('spot', n1(0), n0(2)), n0(6), n0(7)), g)
        add(n6(n0(2), n2(n0(1), n0(2), (BE, 0)), n0(3)), g)
        add(n6(n0(2), n0(3), n0(3)), g)
    for g in [('next', G_BIG)]:
        add((n0(2), n0(3)), g); add(n6(n0(2), n0(6), n0(7)), g); add(n6(n0(2), (n0(6), n0(7)), (n0(7), n0(6))), g)
    rnd = random.Random(7)
    def rn(d):
        k = rnd.randrange(16 if d > 0 else 3)
        ax = [1, 2, 3, 6, 7, 12, 13, 14, 15, 0]
        if k == 0 or d == 0 and k == 2: return n0(rnd.choice(ax))
        if k == 1: return n1(rnd.choice([0, 3, (1, 2)]))
        if k == 2: return n0(rnd.choice(ax))
        if k == 3: return (rn(d - 1), rn(d - 1))
        if k == 4: return n2(rn(d - 1), rn(d - 1), rnd.choice([None, None] + [(b, 0) for b in BELLS] + [(BA, (0, 4))]),
                              rnd.choice(SOCKS))
        if k == 5: return n3(rn(d - 1))
        if k == 6: return n4(rn(d - 1))
        if k == 7: return n5(rn(d - 1), rn(d - 1))
        if k in (8, 9): return n6(rn(d - 1), rn(d - 1), rn(d - 1))
        if k == 10: return n7(rn(d - 1), rn(d - 1))
        if k == 11: return n10(rnd.choice([1, 2, 3, 6, 7, 13]), rn(d - 1), rn(d - 1))
        if k == 12: return n11s(rnd.choice(HINTS_S), rn(d - 1))
        if k == 13: return n11d(rnd.choice(HINTS_D), rn(d - 1), rn(d - 1))
        if k == 14: return n12(rn(d - 1), rn(d - 1))
        return mean(rn(d - 1), rnd.choice(BELLS), rn(d - 1), rnd.choice([None, 4]))
    for i in range(220):
        add(rn(rnd.choice([2, 3, 3, 4])), rnd.choice(GOALS),
            sofs=rnd.choice([(), (30,), (30, 22)]))
    return out

PRE = r'''
=/  pre
  |=  [t=* acc=*]
  ^-  *
  ?@  t  acc
  ?>  ?=([* * *] t)
  [-.t $(t +<.t, acc $(t +>.t))]
=/  plain
  |=  l=*
  ^-  *
  ?>  ?=([[* *] *] l)
  =/  es=*  +.l
  :-  [-<.l (pre ->.l 0)]
  |-  ^-  *
  ?@  es  0
  ?>  ?=([[* * * *] *] es)
  [[-<.es ->-.es ->+<.es (pre ->+>.es 0)] $(es +.es)]
=/  ax  |=([a=@ n=*] .*(n [0 a]))
'''

def hoon_driver():
    cs = cases()
    L = [':: +run-shape on raw samples, written by tools/gen/runshapecheck.py; do not edit by hand.',
         ':: Each case prints [%rs name laze id-gen sofs], the sets as lists (order of +rep:in).']
    L.append(PRE)
    for nm, b in zip('ABCDE', BELLS):
        L.append(f'=/  b{nm.lower()}=*  {hoonN(b)}')
    ents = ' '.join(f'[b{nm.lower()} [{hoonN(ENV[b][0])} {"&" if ENV[b][1] else "|"} &]]' for nm, b in zip('ABCDE', BELLS))
    L.append(f'=/  code=*  (~(gas by *(map * *)) `(list [* *])`~[{ents}])')
    L.append('=/  scc=*  (silt `(list *)`~[ba bb bc be])')
    L.append(f'=/  ml=*  (~(gas by *(map * *)) `(list [* *])`~[[ba [{hoonN(nedN(ENV[BA][2]))} 0 ~]] [be [{hoonN(nedN(ENV[BE][2]))} 0 ~]]])')
    L.append(f'=/  top=*  (~(gas by *(map * *)) `(list [* *])`~[[bb {hoonN(nedN(ENV[BB][2]))}]])')
    L.append(f'=/  nary=*  (~(gas by *(map * *)) `(list [* *])`~[[bd [{hoonN(nedN(ENV[BD][2]))} 0 ~]]])')
    L.append(f'=/  sure=*  (~(gas by *(map * *)) `(list [* *])`~[[ba {hoonN(nedN(ENV[BA][3]))}] [be {hoonN(nedN(ENV[BE][3]))}]])')
    L.append('=/  lon=*  [code jets.long-ska.state ~]')
    L.append('=/  cmp  (comp *(set bell) [code jets calls]:long-ska.state ~ ~ ~ *bell)')
    L.append('=/  g=*  ~(run-shape cmp *line-short)')
    L.append('=/  ctx=*  [(ax 62 g) [[scc lon ~ ml top ba] (ax 127 g)]]')
    L.append('=/  run')
    L.append('  |=  [nam=@tas sam=* idg=@ sofs=*]')
    L.append('  ^-  @')
    L.append('  =/  gen=*  [0 1 idg %drop ~ ~ ~ [nary ~ ~ ~ sure] ~ ~ sofs]')
    L.append('  =/  res=*  .*([(ax 2 g) [sam [(ax 14 g) [gen ctx]]]] [9 2 0 1])')
    L.append('  ~&  [%rs nam `*`[(plain (ax 2 res)) (ax 14 (ax 3 res)) (pre (ax 2.047 (ax 3 res)) 0)]]')
    L.append('  0')
    for nm, nom, goal, sup, idg, sofs in cs:
        so = '~' if not sofs else '(silt `(list @)`~[' + ' '.join(map(str, sofs)) + '])'
        L.append(f'=+  (run %{nm} [{hoonN(nom)} {goalH(goal)}] {idg} {so})')
    L.append('0')
    return '\n'.join(L) + '\n'

def tokens(s):
    for m in re.finditer(r'\[|\]|%[a-z0-9-]+|[0-9][0-9.]*', s):
        yield m.group(0)

def parse(toks):
    t = next(toks)
    if t == '[':
        items = []
        while True:
            x = parse(toks)
            if x == ']': break
            items.append(x)
        r = items[-1]
        for x in reversed(items[:-1]): r = (x, r)
        return r
    if t == ']': return ']'
    if t.startswith('%'): return t
    return int(t.replace('.', ''))

def dump(path):
    toks = list(tokens(open(path).read()))
    res = {}
    i = 0
    while i < len(toks):
        if toks[i] == '[' and i + 1 < len(toks) and toks[i + 1] == '%rs':
            it = iter(toks[i:])
            x = parse(it)
            nam = x[1][0][1:]
            res[nam] = x[1][1]
            i += 1
        else:
            i += 1
    return res

def lst(n):
    out = []
    while n != 0:
        out.append(n[0]); n = n[1]
    return out

def listNoun(xs):
    r = 0
    for x in reversed(xs): r = (x, r)
    return r

def normLaze(l):
    """The dumped laze (`[[ned lok] ents]`, an entry `[o way ned lok]`) with each set (a list) sorted: the noun
    the model's `normN` gives."""
    (ned, lok), es = l
    def ents(e):
        if e == 0: return 0
        (o, (way, (n, lk))), rest = e
        return ((o, (way, (n, listNoun(sorted(set(lst(lk))))))), ents(rest))
    return ((ned, listNoun(sorted(set(lst(lok))))), ents(es))

HEAD = '''import lemmas.Ska.RunShape
import lemmas.Compiler.CompSetTreap

/-!
# `+run-shape` against the real compiler

Generated by `tools/gen/runshapecheck.py lean` from the output of `tools/hoon/runshape.hoon`
(2026-11-27; the flat `laze` since the relink of 2026-12-15): for each case the nomm, the goal,
`id-gen` and `sofs`, and what the library's `+run-shape` returned (the `laze`, `id-gen` and `sofs` of the new
`gen`).  The sets are the computable canonical treaps `TSet`, whose `toList` is the order of `+rep:in`
(`+laze-lerf` folds `+look-ord` over the looks, which does not commute); the sets of the result are compared
sorted (`normN`).
-/

set_option maxRecDepth 4000

namespace Formalization
namespace SkaModel
namespace Comp
namespace RunShapeCheck

open Nock Compiler Laze
open Formalization.Compiler (TSet)

/-- The set of a list of atoms. -/
def setOf (l : List Nat) : TSet := l.foldl HoonSet.put HoonSet.empty

/-- A sorted list as a noun. -/
def sortN (l : List Nat) : Noun := listNoun A ((l.eraseDups).mergeSort (fun a b => decide (a ≤ b)))

/-- The noun of a `laze-way`. -/
def wayN : LazeWay → Noun
  | [] => A 0
  | (f, y) :: rest => C (C (A f) (A (if y then 0 else 1))) (wayN rest)

/-- The noun of the entries, their sets sorted. -/
def normE : List (LazeEnt TSet) → Noun
  | [] => A 0
  | e :: rest => C (C (A e.o) (C (wayN e.way) (C e.sure.ned.toNoun (sortN (HoonSet.toList e.sure.lok))))) (normE rest)

/-- The noun of a `laze` with its sets sorted. -/
def normN (l : Laze TSet) : Noun :=
  C (C l.sure.ned.toNoun (sortN (HoonSet.toList l.sure.lok))) (normE l.ents)

'''

def envL():
    L = []
    for nm, b in zip('ABCDE', BELLS):
        L.append(f'def bell{nm} : Bell := {bellL(b)}')
    def sel(f, dflt):
        s = dflt
        for nm, b in reversed(list(zip('ABCDE', BELLS))):
            s = f'if b = bell{nm} then {f(ENV[b])} else {s}'
        return s
    L.append('/-- The environment of the driver. -/')
    L.append('def rsEnv : ShapeEnv where')
    L.append(f'  need b := {sel(lambda e: "some " + nedL(e[2]), "Option.none")}')
    L.append(f'  sure b := {sel(lambda e: nedL(e[3]), "NeedOrd.none")}')
    L.append('  jet _ := false')
    L.append(f'  pure b := {sel(lambda e: "some " + ("true" if e[1] else "false"), "Option.none")}')
    L.append(f'  cod b := {sel(lambda e: "some " + nommL(e[0]), "Option.none")}')
    L.append('')
    L.append('/-- The output: the laze with sorted sets, `id-gen`, `sofs` sorted. -/')
    L.append('def rsOut (o : Option (Laze TSet × RSt TSet)) : Option (Noun × Nat × Noun) :=')
    L.append('  o.map fun (l, st) => (normN l, st.idg, sortN (HoonSet.toList st.sofs))')
    L.append('')
    return '\n'.join(L)

def lean_check(dpath, out):
    d = dump(dpath)
    cs = cases()
    L = [HEAD, envL()]
    miss = 0
    for nm, nom, goal, sup, idg, sofs in cs:
        if nm not in d:
            miss += 1
            continue
        laz, (idg2, sofs2) = d[nm]
        exp = f'some ({nounL(normLaze(laz))}, {idg2}, {nounL(listNoun(sorted(set(lst(sofs2)))))})'
        L.append(f'-- {nm}')
        L.append(f'#guard rsOut (runShape rsEnv {nommL(nom)} {goalL(goal)} ⟨{idg}, setOf [{", ".join(map(str, sofs))}]⟩) =')
        L.append(f'  {exp}')
    L.append('\nend RunShapeCheck\nend Comp\nend SkaModel\nend Formalization')
    open(out, 'w').write('\n'.join(L) + '\n')
    print(f'{len(cs) - miss} guards, {miss} cases missing from the dump', file=sys.stderr)


AGREE_HEAD = """import lemmas.Ska.RunShapeCheck

/-!
# Step 3: is the shape of `+run-shape` the shape of `+run`'s lazy need?

Generated by `tools/gen/runshapecheck.py agree` (2026-11-27).  What the disabled debug flag
`shape-check` of `member` would assert, executed and not proved: on every distinct nomm of
`RunShapeCheck.lean`, under `[%done ~]`, from a fresh state, `runShape rsEnv`
against `runLC agEnv` (the model of `+run` with calls, `CompRunLC.lean`; `agEnv` is the
environment of the driver as a `CallEnv`, its `sof` the soft test of `+run`, which `runLC`
does not model).  Kinds: `lcNone` (`runLC` has no result: a hint, `%12`, a soft call),
`rsNone`, `same` (the two lazy needs are equal once the registers and the identifiers are
erased), `col` (they differ, but `+laze-collapse` and `+shape-collapse` give the same shape for
the capes `|` and `[| |]`), `diff` (the collapsed shapes differ).
-/

namespace Formalization
namespace SkaModel
namespace Comp
namespace RunShapeCheck

open Nock Compiler Laze

/-- `rsEnv` as the `CallEnv` of `runLC`. -/
def agEnv : CallEnv :=
  ⟨rsEnv.need, rsEnv.sure, fun b => (rsEnv.pure b).getD false, fun _ => Option.none, rsEnv.pure,
   fun mp p q b ned => softTest rsEnv p q b Option.none ned (rsEnv.sure b) (some mp) == some true⟩

mutual
/-- A `laze` with its identifiers erased. -/
def eraseS : Laze RL → Noun
  | mk s f b => C (C s.ned.toNoun (sortN s.lok.l)) (C (eraseSF f) (eraseSB b))
def eraseSF : List ((Nat × Laze RL) × (Nat × Laze RL)) → Noun
  | [] => A 0
  | ((_, ly), (_, ln)) :: rest => C (C (C (A 0) (eraseS ly)) (C (A 0) (eraseS ln))) (eraseSF rest)
def eraseSB : List (Nat × Laze RL) → Noun
  | [] => A 0
  | (_, l) :: rest => C (C (A 0) (eraseS l)) (eraseSB rest)
end

mutual
/-- A `need-lazy` with its registers and blocks erased. -/
def eraseL : Lazy RL → Noun
  | Lazy.mk s f b => C (C (needToOrd s.ned).toNoun (sortN s.lok.l)) (C (eraseLF f) (eraseLB b))
def eraseLF : List ((Nat × Lazy RL) × (Nat × Lazy RL)) → Noun
  | [] => A 0
  | ((_, ly), (_, ln)) :: rest => C (C (C (A 0) (eraseL ly)) (C (A 0) (eraseL ln))) (eraseLF rest)
def eraseLB : List (Nat × Lazy RL) → Noun
  | [] => A 0
  | (_, l) :: rest => C (C (A 0) (eraseL l)) (eraseLB rest)
end

/-- A hint, `%12` or `%mean` anywhere (`runLC` has none of them). -/
def hintedAny : Nomm → Bool
  | Nomm.cons p q => hintedAny p || hintedAny q
  | Nomm.n2 p q _ => hintedAny p || hintedAny q
  | Nomm.n3 p => hintedAny p
  | Nomm.n4 p => hintedAny p
  | Nomm.n5 p q => hintedAny p || hintedAny q
  | Nomm.n6 p q r => hintedAny p || hintedAny q || hintedAny r
  | Nomm.n7 p q => hintedAny p || hintedAny q
  | Nomm.n10 _ v q => hintedAny v || hintedAny q
  | Nomm.n11s .. => true
  | Nomm.n11d .. => true
  | Nomm.n12 .. => true
  | Nomm.mean .. => true
  | _ => false

/-- The kind of a nomm: 5 a hint, `%12` or `%mean` somewhere (not compared), 0 `lcNone`, 1 `rsNone`, 2 `same`, 3 `col`, 4 `diff`. -/
def kind (n : Nomm) : Nat :=
  if hintedAny n then 5 else
  match (runLC (Map := FM) agEnv n CGoalL.done [] (genAt 0 1)).map (·.1.laz),
        (runShape (S := RL) rsEnv n GoalS.done ⟨0, ⟨[]⟩⟩).map (·.1) with
  | Option.none, _ => 0
  | _, Option.none => 1
  | some a, some b =>
    if eraseL a = eraseS b then 2 else
    let capes := [Cape.no, Cape.cell Cape.no Cape.no]
    if capes.all (fun c => shapeCol 64 a c == lazeCollapse 64 b c) then 3 else 4

/-- The tally: how many nomms of each kind. -/
def tally (ns : List Nomm) : List Nat :=
  [0, 1, 2, 3, 4, 5].map fun k => (ns.filter fun n => kind n == k).length

/-- The first nomm of a kind. -/
def firstOf (ns : List Nomm) (k : Nat) : Option Nat := ns.findIdx? fun n => kind n == k

"""

def agree(out):
    cs = cases()
    seen = []
    for nm, nom, goal, sup, idg, sofs in cs:
        if nom not in seen: seen.append(nom)
    rnd = random.Random(11)
    def rh(d):
        k = rnd.randrange(12 if d > 0 else 2)
        ax = [1, 2, 3, 6, 7, 12, 13, 14, 15, 0]
        if k == 0: return n0(rnd.choice(ax))
        if k == 1: return n1(rnd.choice([0, 3, (1, 2)]))
        if k == 2: return (rh(d - 1), rh(d - 1))
        if k == 3: return n2(rh(d - 1), rh(d - 1), rnd.choice([None, None] + [(b, 0) for b in BELLS] + [(BA, (0, 4))]),
                              rnd.choice(SOCKS))
        if k == 4: return n3(rh(d - 1))
        if k == 5: return n4(rh(d - 1))
        if k == 6: return n5(rh(d - 1), rh(d - 1))
        if k in (7, 8, 9): return n6(rh(d - 1), rh(d - 1), rh(d - 1))
        if k == 10: return n7(rh(d - 1), rh(d - 1))
        return n10(rnd.choice([1, 2, 3, 6, 7, 13]), rh(d - 1), rh(d - 1))
    while len(seen) < 231 + 400:
        n = rh(rnd.choice([2, 3, 3, 4, 5]))
        if n not in seen: seen.append(n)
    L = [AGREE_HEAD, '/-- The distinct nomms of the driver, then 400 random ones without hints. -/', 'def agNomms : List Nomm := [']
    L.append(',\n'.join('  ' + nommL(n) for n in seen))
    L.append(']')
    L.append('')
    L.append('/-! The tally of 2026-11-30 (track K5: `callL` models the memo-keyed direct call): 380 `same`, no')
    L.append('`rsNone`, `col` or `diff`; 146 with hints; 105 `lcNone`.  On 2026-11-27, before the memo key')
    L.append('was modelled, it was 354 `same` and 131 `lcNone`: 26 nomms with a memo-keyed call moved to `same`. -/')
    L.append('#guard tally agNomms = [105, 0, 380, 0, 0, 146]')
    L.append('\nend RunShapeCheck\nend Comp\nend SkaModel\nend Formalization')
    open(out, 'w').write('\n'.join(L) + '\n')
    print(len(seen), 'nomms', file=sys.stderr)

if __name__ == '__main__':
    if sys.argv[1] == 'hoon':
        open(sys.argv[2], 'w').write(hoon_driver())
        print(len(cases()), 'cases', file=sys.stderr)
    elif sys.argv[1] == 'lean':
        lean_check(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == 'agree':
        agree(sys.argv[2])
