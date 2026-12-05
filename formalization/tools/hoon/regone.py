#!/usr/bin/env python3
"""regone.py (track X4, 2026-12-04, TEST ONLY): COVERAGE of the one-bell theorem on the corpus
with registered cores (`regcorpus.py`).  Every `%done` compile by `member` of a bell alone in its
SCC that does not call itself (480 on the 17 hoon.hoon cases) is put into the disjunct of
`Compiler.OneStat` (`lemmas/Compiler/CompSccOfSoftCall.lean`, the premise of `oneRunS_of_calls`)
that holds at it, or OUTSIDE every disjunct with the reason:
(TRACK K53: `OneStat` is ONE class now, the soft class with the need `memoNeed k ..`, and the
hinted class D0 / D1 is inside it by the theorem `Compiler.oneStat_of_hinted`.  The classes below
are this script's own, older and narrower split (X4 to K35: `classify` still asks one soft call
per nomm of the soft shape); the twin of the definition, conjunct by conjunct, is `cov.py`.  What
`cov.py` reads from here is unchanged: the walk, `hint_ok_m`, `soft_form`, `soft_why`.)

  D0  `oneRunS_of_noCall`: `HintOkM`, no direct call, a constant at every `%mean`
  D1  the first disjunct of `OneStat`: `HintOkM`, `OneCallOk` at every direct callee, `sof` `|`
      at every direct call with no memo key (`SofAtTest .. false`), a constant at every `%mean`
  D2  the second disjunct: the shape `softShape true` (= `softForm false true`,
      `lemmas/Ska/SoftShape.lean`) and `SoftCallStat` at its soft call (`OneCallOk`, a need,
      `sof` `&`; track K35: THROUGH THE CALLEE'S RING, the reason F7 "the callee of the soft
      call has a ring" is gone, a hot driver at the ring is reason E)
  D2k the class of track K30 (`softForm true true`: the soft call beneath a kept `%11` with a
      cell tag; `softChain_static`; since K32 the second disjunct of `OneStat` is at this
      shape, so D2 and D2k are both inside it).  Track K35: the callee may be pure (K31's
      `hK-weaken.patch`: the old reason K is gone)

  regone.py IN.hoon OUT.hoon CKIN.hoon CKOUT.hoon
      an instrumented copy of a library (it can be applied on top of regcorpus.py, sofpush.py,
      softcall.py: no anchor of theirs is cut) and of a driver of `regcorpus.py --driver`
  regone.py --sum out.txt[:+P|:-P] [-v]      the table (committed: regone.txt); `:-u` the
                                              hoon.hoon cases, `:+u` the made ones
  regone.py --loops out.txt[:-u]              the loop half of the table: the swept SCCs with a
                                              ringed callee in a member's `%done` nomm (where
                                              `MemCallOk`, `CallOkTN`, `SoftCallOk` are false), and
                                              the one-bell compiles with such an SCC below them
                                              (needs the `%x3m` prints of regcorpus.py in the run)
  regone.py --show out.txt MUG                one compile: its nomm and its records
  regone.py IN.hoon OUT.hoon CKIN.hoon CKOUT.hoon --members
      (track K33) the same copy with ONE more print, `%x4l`: the skeleton at the `%done` compile
      of every OTHER member (a bell of a swept SCC).  Without the flag the copy is the old one
  regone.py --loopcls out.txt[:-u]            (track K33) the clauses of the two loop disjuncts of
                                              `CalleeHSDSw` at the `%done` compiles of the members
                                              of swept SCCs (needs a run with `--members`)
  regone.py --skel out.txt[:-u]               the skeletons as lines (for a Lean guard)

The prints (raw nouns, bells as mugs, a loobean `0` is yes):
  [%x4m S b rin skel]     `member` after `+inlined`, at a `%done` compile of a one-bell SCC
                          with no self call: the ring of `b` (`(unit [path axe])`) and the
                          SKELETON of the nomm `+inlined` returned: `[100 p q]` a cons,
                          `[0 ax]`, `[1 0]` (the constant is dropped), `[2 p q 0]` an indirect
                          call, `[2 p q key fac]` a direct call (`key`: 0 none, 1 atom, 2 cell),
                          `[3 p]` `[4 p]` `[5 p q]` `[6 p q r]` `[7 p q]` `[10 ax v q]`,
                          `[11 tag q]` (an atom tag), `[111 tag h q]` (a cell tag),
                          `[12 p q]`, `[13 p q ksome fac]` a `%mean`.  `fac` is
                          `[c code pure ring in-scc nary]`: the callee, it has a code entry,
                          the entry's `pure`, it has a `call.cole` entry, it is in `scc`,
                          `nary.cache` has it now
  [%x4c S b c key sof tail ring hot ned sur form]
                          `+run` at `mono` `|`, a direct call that is compiled, after the push
                          of `sof`: the goal is `%done`; `rin` is not `~`; the ring has a hot
                          driver; the mugs of `b-ned` and `b-sur`; the call is
                          `[%2 [%0 1] [%1 f] ..]`
  [%x4d S b c key test]   `+run` at `mono` `|`, a direct call DROPPED (pure callee, product not
                          used): the test of `sof` the compiler does not make there, computed
                          with the need of the callee's `nary.cache` entry (0 `&`, 1 `|`, 2 no
                          entry yet, 3 the test crashes).  `SofAtTest` asks it of every direct
                          call of the nomm with no key, dropped or not
  [%x4e func entries]     the driver, after each case: the poked bell and
                          `[bell need sure]` (mugs; `sure` is that of `[%none ~]` where
                          `sure.cache` has no entry) of every key of `nary.cache`
"""
import os, re, sys, resource
from collections import Counter, OrderedDict, defaultdict

resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
sys.setrecursionlimit(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regcorpus as RC

WALK = r'''++  x4-skel
  |=  $:  n=nomm
          scc=(set bell)
          cod=(map bell code-entry)
          cole=(map bell ring)
          nary=(map bell straight)
      ==
  ^-  *
  =/  fac
    |=  c=bell
    ^-  *
    =/  e  (~(get by cod) c)
    :*  (mug c)
        ?=(^ e)
        ?~(e | pure.u.e)
        (~(has by cole) c)
        (~(has in scc) c)
        (~(has by nary) c)
    ==
  |-  ^-  *
  ?-    n
      [^ *]    [100 $(n -.n) $(n +.n)]
      [%0 *]   [0 p.n]
      [%1 *]   [1 0]
      [%2 *]
    ?~  info.n  [2 $(n p.n) $(n q.n) 0]
    [2 $(n p.n) $(n q.n) ?~(k.u.info.n 0 ?@(u.k.u.info.n 1 2)) (fac b.u.info.n)]
  ::
      [%3 *]   [3 $(n p.n)]
      [%4 *]   [4 $(n p.n)]
      [%5 *]   [5 $(n p.n) $(n q.n)]
      [%6 *]   [6 $(n p.n) $(n q.n) $(n r.n)]
      [%7 *]   [7 $(n p.n) $(n q.n)]
      [%10 *]  [10 p.p.n $(n q.p.n) $(n q.n)]
      [%11 *]
    ?@  p.n  [11 p.n $(n q.n)]
    [111 p.p.n $(n q.p.n) $(n q.n)]
  ::
      [%12 *]  [12 $(n p.n) $(n q.n)]
      [%mean *]
    [13 $(n p.n) $(n q.n) ?=(^ k.n) (fac b.n)]
  ==
::
'''
A_WALK = RC.A_WALK
A_MEM = RC.A_MEM
P_MEM = '''    ~?  &(?=(%done mode) ?=([* ~ ~] scc) !(~(has in (~(gut by calls.long-ska) b ~)) b))
      ^-  *
      :*  %x4m  (mug scc)  (mug b)
          (~(get by call.cole.jets.long-ska) b)
          (x4-skel nomm scc code.long-ska call.cole.jets.long-ska nary.cache)
      ==
'''
P_MEML = '''    ~?  &(?=(%done mode) !&(?=([* ~ ~] scc) !(~(has in (~(gut by calls.long-ska) b ~)) b)))
      ^-  *
      :*  %x4l  (mug scc)  (mug b)
          (~(get by call.cole.jets.long-ska) b)
          (x4-skel nomm scc code.long-ska call.cole.jets.long-ska nary.cache)
      ==
'''
A_CALL = RC.A_CALL
P_CALL = '''      ~?  !mono
        ^-  *
        :*  %x4c  (mug scc)  (mug b)  (mug b-callee)
            ?~(key 0 ?@(u.key 1 2))
            sof
            ?=(%done -.goal)
            ?=(^ rin)
            ?=(^ (biff rin ~(get by jets-hot)))
            (mug b-ned)
            (mug b-sur)
            &(=([%0 1] p.nomm) =(%1 -.q.nomm))
        ==
'''
A_DROP = RC.A_DROP
P_DROP = '''        =/  x4t=@
          ?:  mono  4
          =/  s  (~(get by nary.cache.gen) b-callee)
          ?~  s  2
          =/  r
            %-  mule  |.
            ?&  ?=(~ key)
                !(sound (made p.nomm sup) need.u.s)
                ?|  (need-soft need.u.s (callee-sure b-callee) less.b-callee)
                    (hinted p.nomm code.long-ska)
                    (hinted q.nomm code.long-ska)
                ==
            ==
          ?:(?=(%& -.r) ?:(p.r 0 1) 3)
        ~?  !mono
          ^-  *
          [%x4d (mug scc) (mug b) (mug b-callee) ?~(key 0 ?@(u.key 1 2)) x4t]
'''
PATCHES = [(A_WALK, WALK, 'b'), (A_MEM, P_MEM, 'a'), (A_CALL, P_CALL, 'b'), (A_DROP, P_DROP, 'a')]
E_ANCHOR = '$(cases t.cases)\n'
E_PRINT = '''~&  ^-  *
    :+  %x4e  (mug func)
    %+  turn  ~(tap by nary.cache.state)
    |=  [k=bell s=straight]
    =/  u  (~(get by sure.cache.state) k)
    [(mug k) (mug need.s) ?~(u (mug [%none ~]) (mug u.u))]
'''

# ---------------------------------------------------------------- the skeleton
T = {t: RC.atom(t) for t in ('bout', 'xray', 'spin', 'jinx', 'live', 'hunk', 'hand', 'lose', 'mean', 'spot',
                             'slog', 'memo')}
STATIC = {T['bout'], T['xray']}
DYNAMIC = {T[t] for t in ('bout', 'xray', 'spin', 'jinx', 'live', 'hunk', 'hand', 'lose', 'mean', 'spot', 'slog')}
SAFEMEMO = {T[t] for t in ('hunk', 'hand', 'lose', 'mean', 'spot', 'memo')}
Y = lambda v: v == 0
FAC = ('c', 'code', 'pure', 'ring', 'ins', 'nary')


def fac(n):
    v = RC.tup(n, 6)
    return dict(c=v[0], code=Y(v[1]), pure=Y(v[2]), ring=Y(v[3]), ins=Y(v[4]), nary=Y(v[5]))


def dec(n):
    """The skeleton as a tuple: ('cons', p, q), ('n0', ax), ('n1',), ('n2', p, q, None | (key, fac)),
    ('n3', p), .., ('n10', ax, v, q), ('n11s', tag, q), ('n11d', tag, h, q), ('n12', p, q),
    ('mean', p, q, ksome, fac)."""
    t, r = n
    if t == 100: return ('cons', dec(r[0]), dec(r[1]))
    if t == 0: return ('n0', r)
    if t == 1: return ('n1',)
    if t == 2:
        p, (q, i) = r
        return ('n2', dec(p), dec(q), None if i == 0 else (i[0], fac(i[1])))
    if t in (3, 4): return ('n%d' % t, dec(r))
    if t in (5, 7, 12): return ('n%d' % t, dec(r[0]), dec(r[1]))
    if t == 6: return ('n6', dec(r[0]), dec(r[1][0]), dec(r[1][1]))
    if t == 10: return ('n10', r[0], dec(r[1][0]), dec(r[1][1]))
    if t == 11: return ('n11s', r[0], dec(r[1]))
    if t == 111: return ('n11d', r[0], dec(r[1][0]), dec(r[1][1]))
    if t == 13:
        p, (q, (k, f)) = r
        return ('mean', dec(p), dec(q), Y(k), fac(f))
    raise ValueError(t)


def kids(n):
    t = n[0]
    if t in ('n0', 'n1'): return []
    if t in ('cons', 'n5', 'n7', 'n12'): return [n[1], n[2]]
    if t in ('n2', 'mean'): return [n[1], n[2]]
    if t in ('n3', 'n4'): return [n[1]]
    if t == 'n6': return [n[1], n[2], n[3]]
    if t == 'n10': return [n[2], n[3]]
    if t == 'n11s': return [n[2]]
    if t == 'n11d': return [n[2], n[3]]
    raise ValueError(t)


def nodes(n):
    out = [n]; i = 0
    while i < len(out):
        out.extend(kids(out[i])); i += 1
    return out


def hint_ok_m(n):
    """`Compiler.HintOkM` (`CompRunHintMeanClass.lean`): every node, no `%10` at axis 0."""
    return all(not (x[0] == 'n10' and x[1] == 0) for x in nodes(n))


def safe_nomm(n):
    """`safeNomm` (`Ska/FolLoop.lean`, `+safe-nomm`)."""
    t = n[0]
    if t == 'cons': return safe_nomm(n[1]) and safe_nomm(n[2])
    if t == 'n1': return True
    if t == 'n11s': return n[1] in SAFEMEMO and safe_nomm(n[2])
    if t == 'n11d': return n[1] in SAFEMEMO and safe_nomm(n[2]) and safe_nomm(n[3])
    if t == 'mean': return safe_nomm(n[1]) and safe_nomm(n[2])
    return False


def is_tail(n):
    return n[0] == 'n2' and n[1] == ('n0', 1) and n[2][0] == 'n1' and n[3] is not None and n[3][0] == 0


def soft_form(kp, dn, n):
    """`softForm kp dn n` (`Ska/SoftShape.lean`), clause by clause.  Track K38: the direct call
    `[%2 [%0 1] [%1 f] [~ b ~]]` is of the shape at either flag (it was at `dn` only), so the flag
    is read by `%6` alone and the kept clause takes `q` at `False` (`tail_no_six` is gone)."""
    t = n[0]
    if t == 'n2':   # track K47: the indirect call at either flag; its two parts at `False`
        # track K50: the keyless direct call at ANY `p`, `q` (`is_tail` is its instance: `%0`, `%1` are of the shape)
        # track K52: the call at ANY memo key (an atom or a cell) at any `p`, `q`: one line for every `%2`
        return soft_form(kp, False, n[1]) and soft_form(kp, False, n[2])
    if t == 'n6':   # track K37: not under `%next`; K43: under `%next` too where `kp` holds; the parts at the flag
        return (dn or kp) and soft_form(kp, dn, n[1]) and soft_form(kp, dn, n[2]) and soft_form(kp, dn, n[3])
    if t == 'n5':   # track K38; K41: at either flag (the head under `%next` is `+collapse-lazy-atom`); the parts at `False`
        return soft_form(kp, False, n[1]) and soft_form(kp, False, n[2])
    if t == 'n3':   # track K39; K41: at either flag; the part at `False`
        return soft_form(kp, False, n[1])
    if t == 'n4':   # track K40: at either flag (under `%next` `+collapse-lazy-atom` at the soft map)
        return soft_form(kp, False, n[1])
    if t == 'n7': return soft_form(kp, dn, n[2]) and soft_form(kp, False, n[1])
    if t == 'n11s':   # track K51: a kept atom tag where `kp` holds, its formula at `False`
        return ((n[1] not in STATIC and soft_form(kp, dn, n[2])) or
                (kp and n[1] in STATIC and soft_form(kp, False, n[2])))
    if t == 'n11d':
        # track K43: the clue of a dropped hint is `safe-nomm` or of the shape at `False`
        return ((n[1] not in DYNAMIC and (safe_nomm(n[2]) or soft_form(kp, False, n[2])) and soft_form(kp, dn, n[3])) or
                (kp and n[1] in DYNAMIC and soft_form(kp, False, n[3]) and soft_form(kp, False, n[2])))
    if t == 'cons': return soft_form(kp, False, n[1]) and soft_form(kp, False, n[2])
    if t == 'n12':  # track K51: `%12` at either flag (the indirect call's text with the `%spy` block); the parts at `False`
        return soft_form(kp, False, n[1]) and soft_form(kp, False, n[2])
    if t == 'n10': return n[1] != 0 and soft_form(kp, False, n[2]) and soft_form(kp, False, n[3])
    if t == 'mean':   # track K44: `%mean` where `kp` holds; the trap and the formula at `False`
        # track K46: with a computed trap too (the line no longer reads `k`)
        return kp and soft_form(kp, False, n[1]) and soft_form(kp, False, n[2])
    return t in ('n0', 'n1')


def soft_why(dn, n, out):
    """Why `softForm true dn n` is false: the clauses that fail, each named by its node."""
    t = n[0]
    if t == 'n2':
        # track K47: the indirect call is of the shape (it was the reason 'an indirect call'); its parts are walked
        # track K50: the keyless direct call at any `p`, `q` and the call with an atom key are of the shape
        # track K52: and so is the call at any memo key, at any `p`, `q` (the two reasons 'a call with a CELL memo
        # key' and 'a memo-keyed call not of the form [%2 [%0 1] [%1 f]]' are gone)
        soft_why(False, n[1], out); soft_why(False, n[2], out)
    elif t == 'n7':
        soft_why(dn, n[2], out); soft_why(False, n[1], out)
    elif t == 'n11s':
        # track K51: a kept static hint is of the shape (it was the reason 'a kept static hint (%bout, %xray)')
        soft_why(dn and n[1] not in STATIC, n[2], out)
    elif t == 'n11d':
        # track K43: an unsafe clue of a dropped hint is a part (it was the reason
        # 'a dropped cell-tag hint with an unsafe clue'); a `safe-nomm` clue is not run and not walked
        soft_why(dn and n[1] not in DYNAMIC, n[3], out)
        if n[1] in DYNAMIC or not safe_nomm(n[2]): soft_why(False, n[2], out)
    elif t == 'n6':      # track K37: the clause of `%6`; K43: under every goal, the parts at the flag
        soft_why(dn, n[1], out); soft_why(dn, n[2], out); soft_why(dn, n[3], out)
    elif t == 'n5':      # track K38: the clause of `%5`; K41: under every goal
        soft_why(False, n[1], out); soft_why(False, n[2], out)
    elif t in ('n3', 'n4'):   # track K39: `%3`, `%4`; K40, K41: under every goal
        soft_why(False, n[1], out)
    elif t == 'cons':
        soft_why(False, n[1], out); soft_why(False, n[2], out)
    elif t == 'n10':
        if n[1] == 0: out.add('%10 at axis 0')
        soft_why(False, n[2], out); soft_why(False, n[3], out)
    elif t in ('n0', 'n1'):
        pass
    elif t == 'mean':   # track K44, K46: `%mean` is of the shape (with `kp`), constant or not, its parts at `False`
        soft_why(False, n[1], out); soft_why(False, n[2], out)
    else:               # track K51: `%12` is of the shape (it was the reason '%12'); its parts are walked
        assert t == 'n12', t
        for k in kids(n):
            soft_why(False, k, out)


def show(n, d=0):
    t = n[0]; pad = '  ' * d
    if t == 'n0': return pad + '[%%0 %d]' % n[1]
    if t == 'n1': return pad + '[%1 _]'
    if t == 'n2':
        i = n[3]
        s = 'indirect' if i is None else 'callee %d key %s%s%s%s' % (
            i[1]['c'], ('~', 'atom', 'cell')[i[0]], ' RING' if i[1]['ring'] else '', ' pure' if i[1]['pure'] else '',
            ' member' if i[1]['ins'] else '')
        return pad + '%%2 %s\n' % s + '\n'.join(show(k, d + 1) for k in (n[1], n[2]))
    if t == 'mean':
        s = 'trap %d%s%s%s' % (n[4]['c'], ' konst' if n[3] else '', ' RING' if n[4]['ring'] else '',
                               ' pure' if n[4]['pure'] else '')
        return pad + '%%mean %s\n' % s + '\n'.join(show(k, d + 1) for k in (n[1], n[2]))
    if t == 'n10': return pad + '%%10 %d\n' % n[1] + '\n'.join(show(k, d + 1) for k in (n[2], n[3]))
    if t in ('n11s', 'n11d'):
        return pad + '%%11 %%%s%s\n' % (RC.cord(n[1]), ' (cell tag)' if t == 'n11d' else '') + '\n'.join(
            show(k, d + 1) for k in kids(n))
    return pad + {'cons': 'cons'}.get(t, '%' + t[1:]) + '\n' + '\n'.join(show(k, d + 1) for k in kids(n))


# ---------------------------------------------------------------- reading a run
def load(path):
    flt = None
    m = re.match(r'(.*):([+-])(\w+)$', path)
    if m:
        path, flt = m.group(1), (m.group(2), m.group(3))
    for t in ('x4m', 'x4c', 'x4d', 'x4e', 'x4l'):
        RC.TAGS[RC.dots(RC.atom(t))] = t
    LOOPM.clear()
    ev, twice = RC.events(path)
    case = None
    comps = OrderedDict(); dyn = defaultdict(list); drop = defaultdict(list); ends = []; pend = []
    for tag, n in ev:
        if tag == 'case':
            case = RC.cord(n)
            continue
        keep = flt is None or (case is not None and (case.startswith(flt[1]) == (flt[0] == '+')))
        if tag == 'x4m':
            s, (b, (rin, sk)) = n
            if keep:
                comps[(s, b)] = dict(case=case, s=s, b=b, rin=rin, nm=dec(sk))
        elif tag == 'x4l':
            s, (b, (rin, sk)) = n
            if keep:
                LOOPM.append(dict(case=case, s=s, b=b, rin=rin, nm=dec(sk)))
        elif tag == 'x4c':
            v = RC.tup(n, 11)
            dyn[(v[0], v[1])].append(dict(c=v[2], key=v[3], sof=Y(v[4]), tail=Y(v[5]), ring=Y(v[6]), hot=Y(v[7]),
                                          ned=v[8], sur=v[9], form=Y(v[10]), end=None))
            pend.append(dyn[(v[0], v[1])][-1])
        elif tag == 'x4d':
            v = RC.tup(n, 5)
            drop[(v[0], v[1])].append(dict(c=v[2], key=v[3], test=v[4], end=None))
            pend.append(drop[(v[0], v[1])][-1])
        elif tag == 'x4e':
            tab = {e[0]: (e[1][0], e[1][1]) for e in RC.lst(n[1])}
            ends.append((case, n[0], tab))
            for d in pend:
                d['end'] = tab.get(d['c'])
            pend = []
    return comps, dyn, drop, ends, twice


def classify(c, dyn, drop):
    """(class, [reason ..]) of one compile."""
    nm = c['nm']; ns = nodes(nm)
    calls = [x for x in ns if x[0] == 'n2' and x[3] is not None]
    means = [x for x in ns if x[0] == 'mean']
    dy = dyn.get((c['s'], c['b']), []); dr = drop.get((c['s'], c['b']), [])
    c['ncall'] = len(calls); c['nmean'] = len(means); c['size'] = len(ns)
    c['nsoft'] = sum(1 for d in dy if d['sof']); c['nhard'] = sum(1 for d in dy if not d['sof'])
    c['ndrop'] = len(dr)
    c['ringc'] = sum(1 for x in calls if x[3][1]['ring'])
    why = []
    if not hint_ok_m(nm):
        why.append('A. `HintOkM` false: a `%10` at axis 0')
    # ---- OneCallOk at every direct callee (dynamic part at the calls that are compiled)
    oco = []
    for x in calls:
        f = x[3][1]
        if not f['code']: oco.append('a callee with no code entry')
        if f['ins']: oco.append('a callee in the SCC')
    for d in dy:
        if d['hot']: oco.append('a hot driver')
        if d['key'] != 2 and d['end'] is None: oco.append('a callee with no `nary.cache` entry after the case (`D c`)')
        elif d['key'] != 2 and d['end'] != (d['ned'], d['sur']):
            oco.append('the need or the sure need read at the call is not the table\'s (`envb` against `env`)')
    for d in dr:
        if d['end'] is None: oco.append('a DROPPED callee with no `nary.cache` entry after the case (`D c`)')
    mk = [x for x in means if not (x[3] and x[4]['pure'])]
    soft = [d for d in dy if d['sof']]
    droptest = [d for d in dr if d['key'] == 0 and d['test'] == 0]
    dropbad = [d for d in dr if d['key'] == 0 and d['test'] == 3]
    if not soft:
        # D0 / D1
        if mk: why.append('C. a `%mean` with no constant (`meanKonst` is none: the trap is not pure or its product unknown)')
        if droptest: why.append('D. a DROPPED call whose test of `sof` is `&` (`SofAtTest .. false` fails where the compiler makes no test)')
        if dropbad: why.append('D. a DROPPED call whose test of `sof` crashes')
        for o in sorted(set(oco)): why.append('E. `OneCallOk`: ' + o)
        if why: return 'OUT', why
        return ('D0' if not calls else 'D1'), []
    # a soft event
    sh = soft_form(False, True, nm); shk = soft_form(True, True, nm)
    if shk:
        assert len(calls) == 1 and len(dy) == 1 and not dr, (c['b'], len(calls), len(dy))
        f = calls[0][3][1]
        # track K35: `SoftCallStat` asks no `envb.ring c = none` (the old reason F7) and no
        # `envb.pure c = false` (the old reason K) any more; the counts of both are printed in --sum
        c['f7'] = bool(f['ring']); c['kpure'] = bool(not sh and f['pure'])
        for o in sorted(set(oco)): why.append('E. `OneCallOk`: ' + o)
        if why: return 'OUT', why
        return ('D2' if sh else 'D2k'), []
    r = set(); soft_why(True, nm, r)
    if c['nhard'] or c['ndrop'] or len(calls) > c['nsoft']:
        why.append('B1. a soft call AND another direct call in one nomm')
    elif c['nsoft'] > 1:
        why.append('B2. more than one soft call, no other direct call')
    else:
        why.append('B3. one soft call, no other direct call, a nomm outside the shape')
    c['shape'] = sorted(r)
    if any(d['ring'] for d in soft): why.append('(and a soft callee has a ring)')
    return 'OUT', why


def summ(args):
    verbose = '-v' in args
    args = [a for a in args if a != '-v']
    comps, dyn, drop, ends, twice = load(args[0])
    print('%s: %d one-bell `%%done` compiles (a bell alone in its SCC, no self call), %d case ends%s' % (
        args[0], len(comps), len(ends), ', the output holds two evaluations (the first is read)' if twice else ''))
    cls = Counter(); reasons = defaultdict(list); shapes = Counter(); first_shape = {}
    for c in comps.values():
        k, why = classify(c, dyn, drop)
        c['cls'] = k; c['why'] = why
        cls[k] += 1
        for w in why:
            reasons[w].append(c)
        if 'shape' in c:
            for s in c['shape']:
                shapes[s] += 1
                if s not in first_shape or c['size'] < first_shape[s]['size']:
                    first_shape[s] = c
    tot = len(comps)
    print()
    print('| disjunct | compiles | of a ringed bell | with a ringed direct callee |')
    print('|---|---|---|---|')
    name = {'D0': 'D0 no direct call (`oneRunS_of_noCall`)', 'D1': 'D1 direct calls, no soft event (`OneStat`, first)',
            'D2': 'D2 the soft class `softShape true` (`OneStat`, second)',
            'D2k': 'D2k the soft class with a kept hint (`softForm true true`, K30; in `OneStat` since K32)',
            'OUT': 'OUTSIDE every disjunct'}
    for k in ('D0', 'D1', 'D2', 'D2k', 'OUT'):
        cs = [c for c in comps.values() if c['cls'] == k]
        print('| %s | %d | %d | %d |' % (name[k], len(cs), sum(1 for c in cs if c['rin'] != 0),
                                         sum(1 for c in cs if c['ringc'])))
    print('| total | %d | %d | %d |' % (tot, sum(1 for c in comps.values() if c['rin'] != 0),
                                        sum(1 for c in comps.values() if c['ringc'])))
    ins = [c for c in comps.values() if c['cls'] in ('D2', 'D2k')]
    print()
    print('track K35 (the SCC side of F7; `SoftCallStat` through the ring, no impurity asked): of the %d compiles in'
          % len(ins))
    print('  D2 / D2k, %d have a RINGED soft callee (the old reason F7: D2 %d, D2k %d) and %d a pure callee under a kept'
          % (sum(1 for c in ins if c.get('f7')), sum(1 for c in ins if c.get('f7') and c['cls'] == 'D2'),
             sum(1 for c in ins if c.get('f7') and c['cls'] == 'D2k'), sum(1 for c in ins if c.get('kpure'))))
    print('  hint (the old reason K); a soft compile left OUTSIDE with the old reason F7 beside another: %d'
          % sum(1 for c in comps.values() if c['cls'] == 'OUT' and c.get('f7')))
    print()
    prim = Counter(c['why'][0] for c in comps.values() if c['cls'] == 'OUT')
    print('OUTSIDE, by the FIRST reason of each compile (a compile has one first reason):')
    for w, n in sorted(prim.items()):
        cs = [c for c in comps.values() if c['cls'] == 'OUT' and c['why'][0] == w]
        m = min(cs, key=lambda c: c['size'])
        f = cs[0]
        print('  %4d  %s' % (n, w))
        print('        smallest: case %s, bell %d%s, %d nodes, %d direct calls (%d soft, %d `sof` `|`, %d dropped), %d `%%mean`' % (
            m['case'], m['b'], ring(m), m['size'], m['ncall'], m['nsoft'], m['nhard'], m['ndrop'], m['nmean']))
        print('        first:    case %s, bell %d%s, %d nodes' % (f['case'], f['b'], ring(f), f['size']))
        print('        by case: %s' % ' '.join('%s %d' % kv for kv in Counter(c['case'] for c in cs).items()))
    print()
    print('Every reason, counted at every compile it holds at (a compile may have several):')
    for w, cs in sorted(reasons.items()):
        print('  %4d  %s' % (len(cs), w))
    print()
    print('The nomms with a soft event outside the shape `softForm true true`: the clauses of the shape that fail')
    print('(counted per compile; a compile may fail several):')
    for s, n in shapes.most_common():
        m = first_shape[s]
        print('  %4d  %s   (smallest: case %s, bell %d, %d nodes)' % (n, s, m['case'], m['b'], m['size']))
    sig = Counter(tuple(c['shape']) for c in comps.values() if 'shape' in c)
    print('  as sets:')
    for s, n in sig.most_common():
        print('  %4d  %s' % (n, ' + '.join(s) if s else '(the shape holds: only the count of calls differs)'))
    sc = [c for c in comps.values() if c['nsoft']]
    if sc:
        sd = lambda c: [d for d in dyn[(c['s'], c['b'])] if d['sof']]
        print('  the %d compiles with a soft event: %d soft calls, %d of them tail calls (goal `%%done`), %d to a RINGED callee;'
              % (len(sc), sum(c['nsoft'] for c in sc), sum(1 for c in sc for d in sd(c) if d['tail']),
                 sum(1 for c in sc for d in sd(c) if d['ring'])))
        print('    compiles whose soft calls are all tail calls %d; with one soft call %d; with a `sof` `|` or dropped call beside it %d;'
              % (sum(1 for c in sc if all(d['tail'] for d in sd(c))), sum(1 for c in sc if c['nsoft'] == 1),
                 sum(1 for c in sc if c['nhard'] or c['ndrop'])))
        print('    with a ringed soft callee %d; nomm of the shape but for its calls (only %%0 %%1 cons %%7 %%10 %%11) %d'
              % (sum(1 for c in sc if any(d['ring'] for d in sd(c))),
                 sum(1 for c in sc if not (set(c.get('shape', [])) - {'a tail-form call under another goal (in a cons, a subject, a %10)',
                                                                       'a memo-keyed call', 'a call not of the form [%2 [%0 1] [%1 f]]'}))))
    print()
    # ---- the conjuncts, at every call
    dy = [d for k in comps for d in dyn.get(k, [])]; dr = [d for k in comps for d in drop.get(k, [])]
    st = [x for c in comps.values() for x in nodes(c['nm']) if x[0] == 'n2' and x[3] is not None]
    mn = [x for c in comps.values() for x in nodes(c['nm']) if x[0] == 'mean']
    print('The conjuncts at the calls of the one-bell compiles:')
    print('  static direct calls %d: code entry %d, callee in the SCC %d, callee pure %d, callee RINGED %d, memo key %d (cell %d),'
          % (len(st), sum(1 for x in st if x[3][1]['code']), sum(1 for x in st if x[3][1]['ins']),
             sum(1 for x in st if x[3][1]['pure']), sum(1 for x in st if x[3][1]['ring']),
             sum(1 for x in st if x[3][0]), sum(1 for x in st if x[3][0] == 2)))
    print('    `nary.cache` has the callee when the compile starts %d' % sum(1 for x in st if x[3][1]['nary']))
    print('  compiled by `+run` %d: `sof` `&` %d (ringed callee %d; tail goal %d; tail form %d), `sof` `|` %d (ringed %d), hot %d,'
          % (len(dy), sum(1 for d in dy if d['sof']), sum(1 for d in dy if d['sof'] and d['ring']),
             sum(1 for d in dy if d['sof'] and d['tail']), sum(1 for d in dy if d['sof'] and d['form']),
             sum(1 for d in dy if not d['sof']), sum(1 for d in dy if not d['sof'] and d['ring']),
             sum(1 for d in dy if d['hot'])))
    nk = [d for d in dy if d['key'] != 2]
    print('    the need and the sure need read are those of `nary.cache` / `sure.cache` after the case: %d of %d (no entry %d)'
          % (sum(1 for d in nk if d['end'] == (d['ned'], d['sur'])), len(nk), sum(1 for d in nk if d['end'] is None)))
    print('    of those, the need alone: %d, the sure need alone: %d'
          % (sum(1 for d in nk if d['end'] and d['end'][0] == d['ned']), sum(1 for d in nk if d['end'] and d['end'][1] == d['sur'])))
    print('  DROPPED by `+run` %d: keyless %d; the test of `sof` there: `&` %d, `|` %d, no `nary.cache` entry yet %d, crash %d;'
          % (len(dr), sum(1 for d in dr if d['key'] == 0), sum(1 for d in dr if d['test'] == 0),
             sum(1 for d in dr if d['test'] == 1), sum(1 for d in dr if d['test'] == 2), sum(1 for d in dr if d['test'] == 3)))
    print('    the callee has a `nary.cache` entry after the case: %d' % sum(1 for d in dr if d['end'] is not None))
    print('  `%%mean` %d: with a constant `k` %d, trap pure %d, `meanKonst` some %d, trap RINGED %d, trap code entry %d'
          % (len(mn), sum(1 for x in mn if x[3]), sum(1 for x in mn if x[4]['pure']),
             sum(1 for x in mn if x[3] and x[4]['pure']), sum(1 for x in mn if x[4]['ring']),
             sum(1 for x in mn if x[4]['code'])))
    print('  compiles: with a soft event %d, `HintOkM` %d, shape `softShape true` %d, shape `softForm true true` %d'
          % (sum(1 for c in comps.values() if c['nsoft']), sum(1 for c in comps.values() if hint_ok_m(c['nm'])),
             sum(1 for c in comps.values() if soft_form(False, True, c['nm'])),
             sum(1 for c in comps.values() if soft_form(True, True, c['nm']))))
    if verbose:
        print()
        for c in comps.values():
            print('%-6s %-11d %-3s %4d nodes, calls %d (soft %d hard %d drop %d ring %d), mean %d%s%s' % (
                c['case'], c['b'], c['cls'], c['size'], c['ncall'], c['nsoft'], c['nhard'], c['ndrop'], c['ringc'],
                c['nmean'], ring(c), ('  ' + ' / '.join(c['why'])) if c['why'] else ''))


def loops(path):
    """The loop half of the table (`CalleeHSDSw`): `MemCallOk` / `CallOkTN` / `SoftCallOk` ask NO
    `call.cole` entry at every direct call of a member's `%done` nomm.  Needs the `%x3m` prints of
    regcorpus.py in the same run."""
    comps, dyn, drop, ends, twice = load(path)
    for c in comps.values():
        c['cls'], c['why'] = classify(c, dyn, drop)
    R = RC.load(path)
    fin = R['comp']['final']
    lp = defaultdict(list)
    for case, s, b, rg, calls in fin:
        lp[s].append((case, b, rg, calls))
    dc = lambda calls: [x for x in calls if not x['mean']]
    bad = {s: [(b, x) for case, b, rg, calls in ms for x in dc(calls) if x['ring']] for s, ms in lp.items()}
    print('%s: swept SCCs %d; with a direct call to a RINGED bell in a member\'s `%%done` nomm %d (only to members %d, only outside %d)'
          % (path, len(lp), sum(1 for s in lp if bad[s]), sum(1 for s in lp if bad[s] and all(x['ins'] for b, x in bad[s])),
             sum(1 for s in lp if bad[s] and not any(x['ins'] for b, x in bad[s]))))
    print('  `%%done` compiles of members %d, with such a call %d; their direct calls %d, to a ringed bell %d (to a member %d)' % (
        len(fin), sum(1 for c in fin if any(x['ring'] for x in dc(c[4]))), sum(len(dc(c[4])) for c in fin),
        sum(1 for c in fin for x in dc(c[4]) if x['ring']), sum(1 for c in fin for x in dc(c[4]) if x['ring'] and x['ins'])))
    print('  by case: %s' % ' '.join('%s %d' % kv for kv in Counter(ms[0][0] for s, ms in lp.items() if bad[s]).items()))
    nbad = sum(1 for s in lp if bad[s])
    where = {}
    for (s, b), c in comps.items():
        where[b] = ('one', s)
    for case, s, b, rg, calls in fin:
        where.setdefault(b, ('loop', s))
    memo = {}

    def good(b):
        if b in memo:
            return memo[b]
        memo[b] = (False, 'cycle')
        k = where.get(b)
        if k is None:
            r = (False, 'a callee with no compile in the run')
        elif k[0] == 'one':
            c = comps[(k[1], b)]
            r = (True, '') if c['cls'] != 'OUT' else (False, 'the bell is outside every disjunct (%s)' % c['why'][0].split('.')[0])
            if r[0]:
                for x in nodes(c['nm']):
                    if x[0] == 'n2' and x[3] is not None and not good(x[3][1]['c'])[0]:
                        r = (False, 'BELOW it: ' + good(x[3][1]['c'])[1].replace('BELOW it: ', '')); break
        else:
            r = (True, '') if not bad[k[1]] else (False, 'a loop with a ringed callee in a `%done` nomm')
            if r[0]:
                for case, m, rg, calls in lp[k[1]]:
                    for x in dc(calls):
                        if not x['ins'] and not good(x['c'])[0]:
                            r = (False, 'BELOW it: ' + good(x['c'])[1].replace('BELOW it: ', '')); break
        memo[b] = r
        return r
    tot = Counter(('inside' if good(b)[0] else good(b)[1]) for (s, b) in comps)
    print('  one-bell compiles %d: is the table\'s `CalleeHSDSw` at the bell within the existing disjuncts, with `D` closed' % len(comps))
    print('  under direct callees (`OneCallOk` and `MemCallOk` ask `D c`)?  (for a loop only the ring clause is evaluated)')
    for k, v in tot.most_common():
        print('    %4d  %s' % (v, k))
    loc = sorted((c for c in comps.values() if c['cls'] != 'OUT' and not good(c['b'])[0]), key=lambda c: c['size'])
    for c in loc[:3]:
        print('    smallest blocked from below: case %s, bell %d, %d nodes' % (c['case'], c['b'], c['size']))
    print('  swept SCCs with no ringed call in a `%%done` nomm, in themselves and below: %d of %d'
          % (sum(1 for s in lp if all(good(m[1])[0] for m in lp[s])), len(lp)))
    # Track K33: since the loop half of `CalleeHSDSw` is the loop gate's conclusion (`Compiler.SccLoopOut`,
    # `SccLoopGate`), the record asks NOTHING of the calls of a member's `%done` nomm.  The same closure
    # with no loop excluded by its own calls (a loop still needs its outside callees inside, because
    # whoever proves the gate's conclusion compiles them: the premise `CCBelowD` of the field).
    for s in lp:
        bad[s] = []
    memo.clear()
    tot = Counter(('inside' if good(b)[0] else good(b)[1]) for (s, b) in comps)
    print('  SINCE TRACK K33 (the loop half is `SccLoopOut`, no clause on the calls of a member): swept SCCs outside')
    print('  the record by a clause on their own calls 0 of %d (it was %d); the same closure:' % (len(lp), nbad))
    for k, v in tot.most_common():
        print('    %4d  %s' % (v, k))
    print('  swept SCCs inside, in themselves and below: %d of %d'
          % (sum(1 for s in lp if all(good(m[1])[0] for m in lp[s])), len(lp)))
    for nam in ('add', 'ring1'):
        ms = [(s, m) for s in lp for m in lp[s] if m[0] == nam]
        if ms:
            print('  case %s: its swept SCC(s) inside: %s' % (nam, all(good(m[1])[0] for s, m in ms)))


LOOPM = []          # the `%x4l` records of the last `load`


def dir_ok(n):
    """`Compiler.DirOk` (`CompRunRClass.lean`); the node kinds outside it."""
    out = Counter()
    for x in nodes(n):
        t = x[0]
        if t in ('n11s', 'n11d', 'n12', 'mean'):
            out[{'n11s': '%11 atom tag', 'n11d': '%11 cell tag', 'n12': '%12', 'mean': '%mean'}[t]] += 1
        elif t == 'n10' and x[1] == 0:
            out['%10 at axis 0'] += 1
    return out


def soft_free(n):
    """`Compiler.SoftFree` (`CompRunSoftLift.lean`)."""
    t = n[0]
    if t in ('n0', 'n1'): return True
    if t in ('cons', 'n7'): return soft_free(n[1]) and soft_free(n[2])
    if t == 'n10': return n[1] != 0 and soft_free(n[2]) and soft_free(n[3])
    return False


def soft_chain(n):
    """The SHAPE of the old `Compiler.SoftChainOk` (`CompRunSoftChain.lean`): `%7`s with a `SoftFree`
    `p`, ending in `[%2 [%0 1] [%1 f] b ~]`.  Returns the facts of the tail call, or None."""
    while n[0] == 'n7':
        if not soft_free(n[1]): return None
        n = n[2]
    return n[3][1] if is_tail(n) else None


def loopcls(path):
    """Track K33: the clauses of the two loop disjuncts of `CalleeHSDSw` (`CompSccOfSweep.lean`) that
    execution can state, at the `%done` compile of every member of a swept SCC.
    First disjunct `SccLoopDataSDSw` -> `MemDoneRestSDStr`: `DirOk nm`, and `MemCallOk` at every direct
    call (a code entry, NO RING, with no key `sof` `|`).  Second disjunct `SccLoopDataDSSw` ->
    `MemDoneRestDS` -> `MemRunS`: the old `SoftChainOk` (its shape, and `SoftCallOk` at the tail: no
    ring, `sof` `&`), or `DirOk` with `CallOkTN` at every direct call (the clauses of the first)."""
    comps, dyn, drop, ends, twice = load(path)
    L = list(LOOPM)
    n = len(L)
    sccs = defaultdict(list)
    for c in L:
        sccs[c['s']].append(c)
    why = Counter(); tot = Counter(); nsoftc = 0; ncall = 0
    for c in L:
        nm = c['nm']; ns = nodes(nm)
        calls = [x for x in ns if x[0] == 'n2' and x[3] is not None]
        d = dir_ok(nm)
        dy = dyn.get((c['s'], c['b']), []); dr = drop.get((c['s'], c['b']), [])
        ncall += len(calls)
        c['dirok'] = not d
        c['ring'] = any(x[3][1]['ring'] for x in calls)
        c['nocode'] = any(not x[3][1]['code'] for x in calls)
        c['soft'] = any(x['sof'] and x['key'] == 0 for x in dy) or any(x['key'] == 0 and x['test'] != 1 for x in dr)
        nsoftc += sum(1 for x in dy if x['sof'] and x['key'] == 0)
        c['count'] = (len(dy) + len(dr) == len(calls))
        t = soft_chain(nm)
        c['chain'] = t is not None
        c['chainok'] = t is not None and not t['ring'] and len(dy) == 1 and dy[0]['sof'] and not dr
        c['A'] = c['dirok'] and not c['ring'] and not c['soft'] and not c['nocode']
        c['Ar'] = c['dirok'] and not c['soft'] and not c['nocode']          # with the ring clause cured
        c['B'] = c['chainok'] or c['A']
        c['Br'] = (t is not None and len(dy) == 1 and dy[0]['sof'] and not dr) or c['Ar']
        for k in d: why[k] += 1
        for k in ('dirok', 'ring', 'nocode', 'soft', 'count', 'chain', 'chainok', 'A', 'Ar', 'B', 'Br'):
            tot[k] += bool(c[k])
    S = len(sccs)
    allm = lambda k: sum(1 for ms in sccs.values() if all(m[k] for m in ms))
    print('%s: `%%done` compiles of members of swept SCCs %d, in %d SCCs; their direct calls %d' % (path, n, S, ncall))
    print('  (the static calls are the compiled plus the dropped ones at %d of %d compiles)' % (tot['count'], n))
    print('  clause                                                         FALSE at (compiles)   SCCs with every member inside')
    print('  `DirOk nm` (first disjunct; second class of `MemRunS`)          %4d of %d            %d of %d' % (n - tot['dirok'], n, allm('dirok'), S))
    for k, v in why.most_common():
        print('      a node outside `DirOk`: %-22s at %4d compiles' % (k, v))
    print('  no ring at every direct call (`MemCallOk`, `CallOkTN`)          %4d of %d            %d of %d' % (tot['ring'], n, sum(1 for ms in sccs.values() if not any(m['ring'] for m in ms)), S))
    print('  `sof` `|` at every direct call with no key                      %4d of %d            %d of %d   (%d soft calls compiled)' % (tot['soft'], n, sum(1 for ms in sccs.values() if not any(m['soft'] for m in ms)), S, nsoftc))
    print('  a code entry at every direct callee (`CodePure`)                %4d of %d' % (tot['nocode'], n))
    print('  the shape of the old `SoftChainOk` (first class of `MemRunS`)   %4d of %d            %d of %d' % (n - tot['chain'], n, allm('chain'), S))
    print('      .. and `SoftCallOk` at its tail (no ring, `sof` `&`)        %4d of %d            %d of %d' % (n - tot['chainok'], n, allm('chainok'), S))
    print('  FIRST DISJUNCT, every executable clause                         %4d of %d            %d of %d' % (n - tot['A'], n, allm('A'), S))
    print('  .. with the ring clause cured (ring form in place)              %4d of %d            %d of %d' % (n - tot['Ar'], n, allm('Ar'), S))
    print('  SECOND DISJUNCT, every executable clause                        %4d of %d            %d of %d' % (n - tot['B'], n, allm('B'), S))
    print('  .. with the ring clause cured                                   %4d of %d            %d of %d' % (n - tot['Br'], n, allm('Br'), S))
    ins = sorted((ms for ms in sccs.values() if all(m['Ar'] for m in ms)), key=lambda ms: sum(len(nodes(m['nm'])) for m in ms))
    for ms in ins[:6]:
        print('    inside with the ring cured: case %s, SCC %d, %d member(s), bell %d%s, %d nodes' % (
            ms[0]['case'], ms[0]['s'], len(ms), ms[0]['b'], ring(ms[0]), sum(len(nodes(m['nm'])) for m in ms)))
    out = sorted((ms for ms in sccs.values() if not all(m['Br'] for m in ms)), key=lambda ms: sum(len(nodes(m['nm'])) for m in ms))
    for ms in out[:4]:
        m = [x for x in ms if not x['Br']][0]
        print('    outside with the ring cured: case %s, SCC %d, bell %d%s, %d nodes: %s%s' % (
            ms[0]['case'], ms[0]['s'], m['b'], ring(m), len(nodes(m['nm'])), ', '.join(dir_ok(m['nm'])) or '-',
            ', a soft call' if m['soft'] else ''))
    print('  by case, SCCs inside the first disjunct with the ring cured: %s' % ' '.join(
        '%s %d/%d' % (k, sum(1 for ms in sccs.values() if ms[0]['case'] == k and all(m['Ar'] for m in ms)), v)
        for k, v in Counter(ms[0]['case'] for ms in sccs.values()).items()))


def ring(c):
    return '' if c['rin'] == 0 else ' (ring %s)' % RC.ringname(c['rin'])


if __name__ == '__main__':
    if sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    elif sys.argv[1] == '--loops':
        loops(sys.argv[2])
    elif sys.argv[1] == '--loopcls':
        loopcls(sys.argv[2])
    elif sys.argv[1] == '--show':
        comps, dyn, drop, ends, twice = load(sys.argv[2])
        for (s, b), c in comps.items():
            if b == int(sys.argv[3]):
                k, why = classify(c, dyn, drop)
                print('case %s, SCC %d, bell %d%s: %s %s' % (c['case'], s, b, ring(c), k, ' / '.join(why)))
                print(show(c['nm']))
                for d in dyn.get((s, b), []):
                    print('  compiled:', ' '.join('%s=%s' % kv for kv in d.items()))
                for d in drop.get((s, b), []):
                    print('  dropped: ', ' '.join('%s=%s' % kv for kv in d.items()))
    elif sys.argv[1] == '--skel':
        comps, dyn, drop, ends, twice = load(sys.argv[2])
        for c in comps.values():
            k, why = classify(c, dyn, drop)
            print(c['case'], c['b'], k, c['nsoft'], repr(c['nm']))
    else:
        src = open(sys.argv[1]).read()
        for anchor, prt, where in PATCHES + ([(A_MEM, P_MEML, 'a')] if sys.argv[5:] == ['--members'] else []):
            assert src.count(anchor) == 1, (anchor, src.count(anchor))
            src = src.replace(anchor, prt + anchor if where == 'b' else anchor + prt)
        open(sys.argv[2], 'w').write(src)
        ck = open(sys.argv[3]).read()
        assert ck.count(E_ANCHOR) == 1, ck.count(E_ANCHOR)
        open(sys.argv[4], 'w').write(ck.replace(E_ANCHOR, E_PRINT + E_ANCHOR))
