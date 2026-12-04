#!/usr/bin/env python3
"""regsoft.py (track K34, 2026-12-04, TEST ONLY): the SHAPES of the soft calls on the corpus with
registered cores (`regcorpus.py`), at every `%done` compile by `member` at `mono` `|`: the
one-bell compiles (a bell alone in its SCC, no self call: 480 on the 17 hoon.hoon cases) and the
final passes of the swept SCCs.  For each soft call (a direct call with no key whose test `sof`
is `&`, lines 4001 to 4008 of the library): the goal it is compiled under, what stands around
it, the form of its subject and of its formula, the callee, and what other calls the nomm has;
and for each compile with a soft event the cases of `+run` that the induction
`Compiler.comp_run_softChain2` (`lemmas/Compiler/CompRunSoftChain2.lean`, the class
`SoftChainOk2`) does not have.

  regsoft.py IN.hoon OUT.hoon
      an instrumented copy of a library (it can be applied on top of regcorpus.py, sofpush.py,
      softcall.py, regone.py: no anchor of theirs is cut); the driver is that of
      `regcorpus.py --driver` (run with runhoonreg.sh)
  regsoft.py --sum out.txt[:+P|:-P] [-v]     the tables (committed: regsoft.txt); `:-u` the
                                              hoon.hoon cases, `:+u` the made ones
  regsoft.py --show out.txt MUG              one compile: its nomm with the record of each call

The prints (raw nouns, bells as mugs, a loobean `0` is yes):
  [%k34m S b one rin skel]   `member` after `+inlined`, mode `%done`: the bell is alone in its
                             SCC and does not call itself; its ring; the SKELETON of the nomm
                             (as regone.py's, and at a direct call `fac` is `[c code pure ring
                             in-scc nary safe]` with `safe` the `+safe-fol-fol` of the formula)
  [%k34c S b c key sof goal soft why]
                             `+run` at `mono` `|`, a direct call that is compiled, after the
                             push of `sof`: the goal (0 `%done`, 1 `%next`, 2 `%pick`), the
                             size of `soft.gen`, and at `sof` `&` the three tests of the
                             disjunction `[need-soft hinted-p hinted-q]`
  [%k34d S b c key test soft]
                             `+run` at `mono` `|`, a direct call DROPPED: the test of `sof`
                             the compiler does not make there (as regone.py's `%x4d`)
  [%k34n S b c konst sound goal soft]
                             `+run` at `mono` `|`, a `%mean`, after its `+callee-need`:
                             `+mean-konst` is not `~`; `(sound p.nomm b-ned)` (at `|` with no
                             constant the case runs `+soft-new` of kind `%mean`)
  [%k34s S b form soft]      `+run` at `mono` `|`, the case `%6`: 0 `+leap` returned a rest;
                             the fork makes its product in one register (`+kerf`) because 1
                             both branches are `+whole`, 2 `+this-only`, 3 `+lazy-big`, 4
                             `+soft-fork`; 5 `+fork` / `+sect` / `+lazy-shut`; the simple form
                             under 6 `%done`, 7 `%next` with a none-equivalent need, 8 `%pick`;
                             9 the simple form runs `+lazy-shut`
The calls of a compile are matched with the nodes of its skeleton by the ORDER in which `+run`
visits them (the tail of a cons before its head, the formula of a `%2` before its subject, the
`r` of a `%6` before its `q` before its test, a `safe-fol-fol` formula and a `safe-nomm` clue
skipped); the match is asserted on the callee of every record.
"""
import os, re, sys, resource
from collections import Counter, OrderedDict, defaultdict

resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
sys.setrecursionlimit(100000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import regcorpus as RC
import regone as R1

WALK = r'''++  k34-skel
  |=  $:  n=nomm
          scc=(set bell)
          cod=(map bell code-entry)
          cole=(map bell ring)
          nary=(map bell straight)
      ==
  ^-  *
  =/  fac
    |=  [c=bell safe=?]
    ^-  *
    =/  e  (~(get by cod) c)
    :*  (mug c)
        ?=(^ e)
        ?~(e | pure.u.e)
        (~(has by cole) c)
        (~(has in scc) c)
        (~(has by nary) c)
        safe
    ==
  |-  ^-  *
  ?-    n
      [^ *]    [100 $(n -.n) $(n +.n)]
      [%0 *]   [0 p.n]
      [%1 *]   [1 0]
      [%2 *]
    ?~  info.n  [2 $(n p.n) $(n q.n) 0]
    :*  2  $(n p.n)  $(n q.n)
        ?~(k.u.info.n 0 ?@(u.k.u.info.n 1 2))
        (fac b.u.info.n (safe-fol-fol q.n))
    ==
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
    [13 $(n p.n) $(n q.n) ?=(^ k.n) (fac b.n |)]
  ==
::
'''
GK = '?:(?=(%done -.goal) 0 ?:(?=(%next -.goal) 1 2))'
P_MEM = '''    ~?  ?=(%done mode)
      ^-  *
      :*  %k34m  (mug scc)  (mug b)
          &(?=([* ~ ~] scc) !(~(has in (~(gut by calls.long-ska) b ~)) b))
          (~(get by call.cole.jets.long-ska) b)
          (k34-skel nomm scc code.long-ska call.cole.jets.long-ska nary.cache)
      ==
'''
P_CALL = '''      ~?  !mono
        ^-  *
        :*  %k34c  (mug scc)  (mug b)  (mug b-callee)
            ?~(key 0 ?@(u.key 1 2))
            sof
            ''' + GK + '''
            ~(wyt by soft.gen)
            ?.(sof 0 [(need-soft b-ned b-sur less.b-callee) (hinted p.nomm code.long-ska) (hinted q.nomm code.long-ska)])
        ==
'''
P_DROP = '''        =/  k34t=@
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
          [%k34d (mug scc) (mug b) (mug b-callee) ?~(key 0 ?@(u.key 1 2)) k34t ~(wyt by soft.gen)]
'''
P_MEAN = '''      ~?  !mono
        ^-  *
        :*  %k34n  (mug scc)  (mug b)  (mug b.nomm)
            ?=(^ konst)
            (sound p.nomm b-ned)
            ''' + GK + '''
            ~(wyt by soft.gen)
        ==
'''
A_LEP = '        =^  nex  gen  $(goal gol.u.lep)\n'
P_LEP = '''        ~?  !mono
          ^-(* [%k34s (mug scc) (mug b) 0 ~(wyt by soft.gen)])
'''
A_KERF = '''          =^  [out=@uwoo pro=@uvre]  gen  (kerf goal)
          $(goal [%next (lazy-from-need this+pro) ~ out])
'''
P_KERF = '''          ~?  !mono
            ^-  *
            :*  %k34s  (mug scc)  (mug b)
                ?:(&((whole q.nomm) (whole r.nomm)) 1 ?:((this-only laz.goal) 2 ?:((lazy-big (soft-less laz.goal)) 3 4)))
                ~(wyt by soft.gen)
            ==
'''
A_FORK = '''        =^  r-cond  gen  re
        =^  [goal-0=next goal-1=next]  gen  (fork goal r-cond)
'''
P_FORK = '''        ~?  !mono
          ^-(* [%k34s (mug scc) (mug b) 5 ~(wyt by soft.gen)])
'''
A_SIMPLE = '''      =^  [goal-0=^goal goal-1=^goal]  gen
        ?.  ?=(%next -.goal)  [[goal goal] gen]
'''
P_SIMPLE = '''      ~?  !mono
        ^-(* [%k34s (mug scc) (mug b) (add 6 ''' + GK + ''') ~(wyt by soft.gen)])
'''
A_SHUT = '      ?.  (lazy-big (soft-less lazy))  (copy nex-cond lazy)\n'
P_SHUT = '''      ~?  &(!mono (lazy-big (soft-less lazy)))
        ^-(* [%k34s (mug scc) (mug b) 9 ~(wyt by soft.gen)])
'''
PATCHES = [(RC.A_WALK, WALK, 'b'), (RC.A_MEM, P_MEM, 'a'), (RC.A_CALL, P_CALL, 'b'), (RC.A_DROP, P_DROP, 'a'),
           (RC.A_MEAN, P_MEAN, 'a'), (A_LEP, P_LEP, 'b'), (A_KERF, P_KERF, 'b'), (A_FORK, P_FORK, 'b'),
           (A_SIMPLE, P_SIMPLE, 'b'), (A_SHUT, P_SHUT, 'b')]
SIX = {0: '`+leap` returns a rest', 1: '`+kerf`: both branches `+whole`', 2: '`+kerf`: `+this-only`',
       3: '`+kerf`: `+lazy-big`', 4: '`+kerf`: `+soft-fork`', 5: '`+fork`, `+sect`, `+lazy-shut`',
       6: 'simple, `%done`', 7: 'simple, `%next` none-equivalent', 8: 'simple, `%pick`',
       9: 'simple with `+lazy-shut`'}
GOAL = ('%done', '%next', '%pick')
Y = R1.Y


# ---------------------------------------------------------------- the skeleton
def dec(n):
    """regone.py's tuples; the `fac` of a direct call has `safe` too."""
    t, r = n
    if t == 100: return ('cons', dec(r[0]), dec(r[1]))
    if t == 0: return ('n0', r)
    if t == 1: return ('n1',)
    if t == 2:
        p, (q, i) = r
        if i == 0: return ('n2', dec(p), dec(q), None)
        f = fac(i[1]); f['key'] = i[0]
        return ('n2', dec(p), dec(q), (i[0], f))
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


def fac(n):
    v = RC.tup(n, 7)
    return dict(c=v[0], code=Y(v[1]), pure=Y(v[2]), ring=Y(v[3]), ins=Y(v[4]), nary=Y(v[5]), safe=Y(v[6]))


def order(n, path, out):
    """The direct calls and `%mean`s of `n` in the order `+run` (at `mono` `|`) reaches them, each
    with its path: the list of `(node, role)` from the root."""
    t = n[0]
    go = lambda k, role: order(k, path + [(n, role)], out)
    if t == 'cons':
        go(n[2], 'cons'); go(n[1], 'cons')
    elif t == 'n2':
        if n[3] is None:
            go(n[2], 'the formula of an indirect call'); go(n[1], 'the subject of an indirect call')
        else:
            out.append((n, path))
            if not n[3][1]['safe']:
                go(n[2], 'the formula of a direct call')
            go(n[1], 'the subject of a direct call')
    elif t in ('n3', 'n4'):
        go(n[1], '%' + t[1:])
    elif t == 'n5':
        go(n[2], '%5'); go(n[1], '%5')
    elif t == 'n12':
        go(n[2], '%12'); go(n[1], '%12')
    elif t == 'n6':
        go(n[3], 'a branch of a %6'); go(n[2], 'a branch of a %6'); go(n[1], 'the test of a %6')
    elif t == 'n7':
        go(n[2], 'the q of a %7'); go(n[1], 'the subject of a %7')
    elif t == 'n10':
        go(n[2], 'the new part of a %10'); go(n[3], 'the edited noun of a %10')
    elif t == 'n11s':
        go(n[2], 'a kept %11 (atom tag)' if n[1] in R1.STATIC else 'a dropped %11 (atom tag)')
    elif t == 'n11d':
        kept = n[1] in R1.DYNAMIC
        go(n[3], 'a kept %11 (cell tag)' if kept else 'a dropped %11 (cell tag)')
        if kept or not R1.safe_nomm(n[2]):
            go(n[2], 'the clue of a kept %11' if kept else 'the clue of a dropped %11')
    elif t == 'mean':
        out.append((n, path))
        go(n[2], 'the q of a %mean'); go(n[1], 'the trap of a %mean')


def form(n):
    """The form of a subject or a formula."""
    t = n[0]
    if t == 'n0': return '[%%0 %s]' % ('1' if n[1] == 1 else 'ax')
    if t == 'n1': return '[%1 k]'
    has = any(x[0] in ('n2', 'mean') for x in R1.nodes(n))
    return {'cons': 'a cons', 'n7': 'a %7', 'n10': 'a %10', 'n11s': 'a %11', 'n11d': 'a %11', 'n2': 'a call',
            'n6': 'a %6'}.get(t, '%' + t.lstrip('n')) + (' with a call or a %mean inside' if has else '')


# ---------------------------------------------------------------- reading a run
def load(path):
    flt = None
    m = re.match(r'(.*):([+-])(\w+)$', path)
    if m:
        path, flt = m.group(1), (m.group(2), m.group(3))
    for t in ('k34m', 'k34c', 'k34d', 'k34n', 'k34s'):
        RC.TAGS[RC.dots(RC.atom(t))] = t
    ev, twice = RC.events(path)
    case = None
    comps = OrderedDict(); dyn = defaultdict(list); six = defaultdict(list)
    for tag, n in ev:
        if tag == 'case':
            case = RC.cord(n)
            continue
        keep = flt is None or (case is not None and (case.startswith(flt[1]) == (flt[0] == '+')))
        if tag == 'k34m':
            s, (b, (one, (rin, sk))) = n
            assert (s, b) not in comps, ('compiled twice', s, b)
            if keep:
                comps[(s, b)] = dict(case=case, s=s, b=b, one=Y(one), rin=rin, nm=dec(sk))
        elif tag == 'k34c':
            v = RC.tup(n, 8)
            why = None if v[7] == 0 else (Y(v[7][0]), Y(v[7][1][0]), Y(v[7][1][1]))
            dyn[(v[0], v[1])].append(dict(kind='call', c=v[2], key=v[3], sof=Y(v[4]), goal=v[5], wyt=v[6], why=why))
        elif tag == 'k34d':
            v = RC.tup(n, 6)
            dyn[(v[0], v[1])].append(dict(kind='drop', c=v[2], key=v[3], test=v[4], wyt=v[5], sof=False, goal=1))
        elif tag == 'k34n':
            v = RC.tup(n, 7)
            dyn[(v[0], v[1])].append(dict(kind='mean', c=v[2], konst=Y(v[3]), sound=Y(v[4]), goal=v[5], wyt=v[6],
                                          sof=False))
        elif tag == 'k34s':
            v = RC.tup(n, 4)
            six[(v[0], v[1])].append((v[2], v[3]))
    for k, c in comps.items():
        out = []; order(c['nm'], [], out)
        ds = dyn.get(k, [])
        assert len(out) == len(ds), ('the records do not match the skeleton', k, len(out), len(ds))
        c['calls'] = []
        for (node, path_), d in zip(out, ds):
            f = node[3][1] if node[0] == 'n2' else node[4]
            assert f['c'] == d['c'] and (node[0] == 'mean') == (d['kind'] == 'mean'), ('order', k, f['c'], d['c'])
            c['calls'].append(dict(node=node, path=path_, d=d, f=f))
        c['six'] = six.get(k, [])
    return comps, twice


# ---------------------------------------------------------------- the cases of the induction
def is_soft_form(node):
    return node[1] == ('n0', 1) and node[2][0] == 'n1'


def soft_event(x):
    d = x['d']
    return (d['kind'] == 'call' and d['sof']) or (d['kind'] == 'mean' and not d['konst'] and not d['sound'])


def call_case(x):
    """(the case of `+run` at a direct call or a `%mean`, whether `comp_run_softChain2` has it)."""
    d, node, f = x['d'], x['node'], x['f']
    if d['kind'] == 'mean':
        if d['konst']: return 'a `%mean` with a constant (`%hcp` / `%hce`)', False
        if d['sound']: return 'a `%mean` with no constant, `+sound` yes (`%hmp` / `%hme`)', False
        return 'a `%mean` with no constant, `+sound` no (`+soft-new` of kind `%mean`)', False
    if d['key']:
        return 'a direct call with a memo key', False
    if d['kind'] == 'drop':
        # the test of the drop stands before `sof` (line 3966): since track K34 the record of the
        # class does not ask the value of `sof`, so the dropped call of the form is a case at either
        if is_soft_form(node):
            return 'a DROPPED call `[%2 [%0 1] [%1 f]]` (the test of `sof` `&` or `|`)', True
        return 'a DROPPED direct call that is not `[%2 [%0 1] [%1 f]]`', False
    if d['sof']:
        if is_soft_form(node): return 'the soft call `[%2 [%0 1] [%1 f]]`, no key', True
        if node[2][0] != 'n1': return 'a soft call whose formula is not a constant', False
        return 'a soft call whose subject is not `[%0 1]` (formula a constant)', False
    # track K34, case 1 of aim 1: the record `SoftCallOk` holds at either value of `sof`
    if is_soft_form(node): return 'the direct call `[%2 [%0 1] [%1 f]]`, no key, not soft (`sof` `|`)', True
    return 'a direct call with no key that is not soft, not of the form `[%2 [%0 1] [%1 f]]`', False


def node_cases(n):
    """The cases of `+run` in `n` other than its direct calls and `%mean`s that the induction lacks."""
    out = Counter()
    for x in R1.nodes(n):
        t = x[0]
        if t == 'n2' and x[3] is None: out['an indirect `%2`'] += 1
        elif t in ('n3', 'n4', 'n5', 'n6', 'n12'): out['`%' + t[1:] + '`'] += 1
        elif t == 'n10' and x[1] == 0: out['`%10` at axis 0'] += 1
        elif t == 'n11s' and x[1] in R1.STATIC: out['a kept `%11` with an atom tag'] += 1
        elif t == 'n11d' and x[1] not in R1.DYNAMIC and not R1.safe_nomm(x[2]):
            out['a dropped `%11` with a cell tag and an unsafe clue'] += 1
    return out


def missing(c):
    out = Counter()
    for x in c['calls']:
        k, has = call_case(x)
        if not has:
            out[k] += 1
    out.update(node_cases(c['nm']))
    # a `%mean` inside a formula or a clue that `+run` skips has no record
    seen = set(id(x['node']) for x in c['calls'])
    sk = sum(1 for x in R1.nodes(c['nm']) if x[0] == 'mean' and id(x) not in seen)
    if sk:
        out['a `%mean` inside a skipped formula or clue (never compiled)'] += 0
    return out


def roles(x):
    return tuple(sorted(set(r for _, r in x['path'])))


def others(c, x):
    """What other calls the nomm has, and where from the soft call `x`."""
    out = []
    mine = set(id(n) for n in R1.nodes(x['node']))
    anc = set(id(n) for n, _ in x['path'])
    i = c['calls'].index(x)
    for j, y in enumerate(c['calls']):
        if y is x:
            continue
        d = y['d']
        k = ('`%mean`' if d['kind'] == 'mean' else 'keyed' if d['key'] else 'dropped' if d['kind'] == 'drop' else
             'soft' if d['sof'] else '`sof` `|`')
        if id(y['node']) in mine: w = 'in its subject'
        elif id(y['node']) in anc: w = 'around it (the soft call is in the subject or formula of that call)'
        elif j < i: w = 'compiled before it (it runs later or in another branch)'
        else: w = 'compiled after it (it runs earlier or in another branch)'
        out.append((k, w, d['wyt'] > 0))
    return out


def tally(title, rows, key, total=None):
    cnt = Counter(key(r) for r in rows)
    print(title)
    for k, v in sorted(cnt.items(), key=lambda kv: (-kv[1], str(kv[0]))):
        print('  %5d  %s' % (v, k))


def summ(args):
    verbose = '-v' in args
    args = [a for a in args if a != '-v']
    comps, twice = load(args[0])
    kinds = (('one', 'ONE-BELL compiles (a bell alone in its SCC, no self call)'),
             ('final', 'FINAL passes of the swept SCCs (a member of a loop)'))
    print('%s: %d `%%done` compiles of `member` at `mono` `|`%s' % (
        args[0], len(comps), ', the output holds two evaluations (the first is read)' if twice else ''))
    for kind, title in kinds:
        cs = [c for c in comps.values() if c['one'] == (kind == 'one')]
        sc = [c for c in cs if any(soft_event(x) for x in c['calls'])]
        soft = [(c, x) for c in sc for x in c['calls'] if x['d']['kind'] == 'call' and x['d']['sof']]
        sm = [(c, x) for c in sc for x in c['calls'] if x['d']['kind'] == 'mean' and soft_event(x)]
        dsoft = [(c, x) for c in cs for x in c['calls'] if x['d']['kind'] == 'drop' and x['d']['test'] == 0 and not x['d']['key']]
        print()
        print('======== %s: %d compiles, %d with a soft event; %d soft calls, %d soft `%%mean`s, %d dropped calls whose test of `sof` is `&`'
              % (title, len(cs), len(sc), len(soft), len(sm), len(dsoft)))
        allc = [(c, x) for c in cs for x in c['calls']]
        print('  all their calls: %d compiled with no key (`sof` `&` %d, `|` %d; at a soft map that is not empty: `&` %d, `|` %d), %d keyed, %d dropped, %d `%%mean`'
              % (sum(1 for c, x in allc if x['d']['kind'] == 'call' and not x['d']['key']),
                 sum(1 for c, x in allc if x['d']['kind'] == 'call' and x['d']['sof']),
                 sum(1 for c, x in allc if x['d']['kind'] == 'call' and not x['d']['key'] and not x['d']['sof']),
                 sum(1 for c, x in allc if x['d']['kind'] == 'call' and x['d']['sof'] and x['d']['wyt']),
                 sum(1 for c, x in allc if x['d']['kind'] == 'call' and not x['d']['key'] and not x['d']['sof'] and x['d']['wyt']),
                 sum(1 for c, x in allc if x['d']['kind'] == 'call' and x['d']['key']),
                 sum(1 for c, x in allc if x['d']['kind'] == 'drop'),
                 sum(1 for c, x in allc if x['d']['kind'] == 'mean')))
        dc = [x for c, x in allc if x['d']['kind'] != 'mean']
        print('  the form of every direct call: subject %s; formula %s' % (
            dict(Counter(form(x['node'][1]) for x in dc)), dict(Counter(form(x['node'][2]) for x in dc))))
        mn = [x['d'] for c, x in allc if x['d']['kind'] == 'mean']
        print('  their `%%mean`s: with a constant %d; with no constant and `+sound` yes %d; with no constant and `+sound` no (a soft event) %d'
              % (sum(1 for d in mn if d['konst']), sum(1 for d in mn if not d['konst'] and d['sound']),
                 sum(1 for d in mn if not d['konst'] and not d['sound'])))
        if kind == 'one':
            one_count(args[0], cs, sc)
        if not soft and not sm:
            continue
        print()
        print('---- A. the soft calls (%d), one property at a time' % len(soft))
        tally('  the goal:', soft, lambda cx: GOAL[cx[1]['d']['goal']])
        tally('  the subject:', soft, lambda cx: form(cx[1]['node'][1]))
        tally('  the formula:', soft, lambda cx: form(cx[1]['node'][2]) + (
            '' if cx[1]['node'][2][0] == 'n1' else ' (`+safe-fol-fol`: skipped)' if cx[1]['f']['safe'] else ' (it is run)'))
        tally('  the callee (ringed / pure / a member of the SCC):', soft, lambda cx: '%s, %s, %s' % (
            'RINGED' if cx[1]['f']['ring'] else 'no ring', 'pure' if cx[1]['f']['pure'] else 'not pure',
            'a member' if cx[1]['f']['ins'] else 'outside the SCC'))
        tally('  why `sof` (`+need-soft` / `+hinted` subject / `+hinted` formula):', soft, lambda cx: ' + '.join(
            w for w, v in zip(('need-soft', 'hinted p', 'hinted q'), cx[1]['d']['why']) if v))
        tally('  `soft.gen` when the call is compiled:', soft, lambda cx: 'empty' if cx[1]['d']['wyt'] == 0 else 'not empty')
        print('  what stands around it (every node from the root to the call, counted once per soft call):')
        rc = Counter(r for c, x in soft for r in set(r for _, r in x['path']))
        for k, v in rc.most_common():
            print('  %5d  in %s' % (v, k))
        print('  %5d  at the root of the nomm' % sum(1 for c, x in soft if not x['path']))
        print('  the other calls of its nomm (counted once per soft call and kind):')
        oc = Counter(); ow = Counter()
        for c, x in soft:
            o = others(c, x)
            for k in set(k for k, w, e in o): oc[k] += 1
            for kw in set((k, w) for k, w, e in o): ow[kw] += 1
            if not o: oc['none'] += 1
        for k, v in oc.most_common():
            print('  %5d  %s' % (v, k))
            for (k2, w), v2 in sorted(ow.items(), key=lambda kv: -kv[1]):
                if k2 == k:
                    print('           %5d  %s' % (v2, w))
        print()
        print('---- B. the SHAPES of the soft calls: goal | subject | formula | callee | around it; "case" says whether')
        print('     `comp_run_softChain2` has the case of the CALL today (the nodes around it are table C)')
        sh = Counter(); ex = {}
        for c, x in soft:
            k = (GOAL[x['d']['goal']], form(x['node'][1]), form(x['node'][2]),
                 '%s%s%s' % ('ringed' if x['f']['ring'] else 'no ring', ', pure' if x['f']['pure'] else '',
                             ', a member' if x['f']['ins'] else ''),
                 roles(x), call_case(x)[1])
            sh[k] += 1
            if k not in ex or R1.nodes(c['nm']).__len__() < ex[k][1]:
                ex[k] = (c, len(R1.nodes(c['nm'])))
        print('| count | goal | subject | formula | callee | around it | case | smallest (case, bell, nodes) |')
        print('|---|---|---|---|---|---|---|---|')
        for k, v in sorted(sh.items(), key=lambda kv: (-kv[1], str(kv[0]))):
            c, sz = ex[k]
            print('| %d | %s | %s | %s | %s | %s | %s | %s %d, %d |' % (
                v, k[0], k[1], k[2], k[3], '; '.join(k[4]) if k[4] else '(the root)', 'yes' if k[5] else 'NO',
                c['case'], c['b'], sz))
        if sm:
            print('  the soft `%%mean`s: %d, by goal: %s' % (len(sm), dict(Counter(GOAL[x['d']['goal']] for c, x in sm))))
        print()
        print('---- C. the compiles with a soft event (%d): the cases of `+run` in the nomm that the induction lacks' % len(sc))
        mis = {(c['s'], c['b']): missing(c) for c in sc}
        per = Counter(); tot = Counter()
        for m in mis.values():
            for k, v in m.items():
                per[k] += 1; tot[k] += v
        inside = sum(1 for m in mis.values() if not m)
        print('  inside the class today (no case lacking): %d of %d' % (inside, len(sc)))
        print('| case of `+run` | compiles with it | nodes | compiles for which it is the ONLY case lacking |')
        print('|---|---|---|---|')
        for k, v in sorted(per.items(), key=lambda kv: (-kv[1], kv[0])):
            print('| %s | %d | %d | %d |' % (k, v, tot[k], sum(1 for m in mis.values() if set(m) == {k})))
        print('  the cases in the order that puts most compiles inside at each step (greedy):')
        done = set(); n_in = inside
        while n_in < len(sc):
            best = None
            for k in sorted(per):
                if k in done: continue
                g = sum(1 for m in mis.values() if m and set(m) <= done | {k})
                # a tie is broken by the count of compiles still outside that have the case
                o = sum(1 for m in mis.values() if k in m and not set(m) <= done)
                if best is None or (g, o) > best[1]: best = (k, (g, o))
            done.add(best[0])
            n_in = inside + sum(1 for m in mis.values() if m and set(m) <= done)
            print('    + %-75s  inside: %d of %d' % (best[0], n_in, len(sc)))
            if n_in == len(sc): break
        sx = Counter()
        for c in sc:
            for f, w in c['six']:
                sx[(SIX[f], 'empty' if w == 0 else 'not empty')] += 1
        if sx:
            print('  the forms of the `%6` in these compiles (a node may give several records: it is re-entered after `+leap` and `+kerf`):')
            for (f, w), v in sorted(sx.items(), key=lambda kv: -kv[1]):
                print('  %5d  %s, `soft.gen` %s' % (v, f, w))
        hard = [(c, x) for c in sc for x in c['calls'] if x['d']['kind'] == 'call' and not x['d']['key'] and not x['d']['sof']]
        print('  their %d direct calls with `sof` `|`: goal %s; `soft.gen` %s; ringed callee %d; pure callee %d; a member %d;' % (
            len(hard), dict(Counter(GOAL[x['d']['goal']] for c, x in hard)),
            dict(Counter('empty' if x['d']['wyt'] == 0 else 'not empty' for c, x in hard)),
            sum(1 for c, x in hard if x['f']['ring']), sum(1 for c, x in hard if x['f']['pure']),
            sum(1 for c, x in hard if x['f']['ins'])))
        print('    subject %s; formula %s' % (dict(Counter(form(x['node'][1]) for c, x in hard)),
                                              dict(Counter(form(x['node'][2]) for c, x in hard))))
        if verbose or kind == 'one':
            print('  the compiles:')
            for c in sorted(sc, key=lambda c: len(R1.nodes(c['nm']))):
                m = mis[(c['s'], c['b'])]
                print('    %-6s %-11d %4d nodes, soft calls %d (goals %s): %s' % (
                    c['case'], c['b'], len(R1.nodes(c['nm'])), sum(1 for x in c['calls'] if x['d']['kind'] == 'call' and x['d']['sof']),
                    ' '.join(GOAL[x['d']['goal']][1:] for x in c['calls'] if x['d']['kind'] == 'call' and x['d']['sof']),
                    '; '.join('%s x%d' % kv for kv in sorted(m.items())) if m else 'INSIDE'))


def one_count(path, cs, sc):
    """The count of the one-bell compiles inside a class: regone.py's D0 and D1 for a compile with no
    soft event, the class `SoftChainOk2` (every case of its nomm in the induction) for one with a
    soft event; the conjuncts of `OneCallOk` that regone.py executes are asked at both."""
    comps, dyn, drop, ends, twice = R1.load(path)
    soft = set((c['s'], c['b']) for c in sc)
    cnt = Counter()
    for c in cs:
        k = (c['s'], c['b'])
        if k not in comps:
            cnt['no record of regone.py'] += 1
            continue
        cls, why = R1.classify(comps[k], dyn, drop)
        oco = [d for d in dyn.get(k, []) if d['hot'] or (d['key'] != 2 and d['end'] != (d['ned'], d['sur']))]
        oco += [d for d in drop.get(k, []) if d['end'] is None]
        if k in soft:
            cnt['a soft event, INSIDE the class `SoftChainOk2`' if not missing(c) and not oco else
                'a soft event, OUTSIDE the class (a case of `+run` lacking)' if not oco else
                'a soft event, a conjunct of `OneCallOk` false'] += 1
        else:
            cnt[{'D0': 'no soft event, no direct call (D0 of regone.py)',
                 'D1': 'no soft event, direct calls (D1 of regone.py)'}.get(cls, 'no soft event, OUTSIDE (%s)' % '; '.join(why))] += 1
    print('  THE COUNT of the %d one-bell compiles (regone.py for those with no soft event):' % len(cs))
    for k, v in sorted(cnt.items(), key=lambda kv: kv[0]):
        print('  %5d  %s' % (v, k))
    print('  %5d  INSIDE in all' % sum(v for k, v in cnt.items() if 'OUTSIDE' not in k and 'false' not in k and 'no record' not in k))


def show_one(path, mug):
    comps, twice = load(path)
    for (s, b), c in comps.items():
        if b != mug:
            continue
        print('case %s, SCC %d, bell %d, %s' % (c['case'], s, b, 'one-bell' if c['one'] else 'a member of a loop'))
        print(R1.show(c['nm']))
        for x in c['calls']:
            d = x['d']
            print('  %s  %s  case: %s  around: %s' % (
                x['f']['c'], ' '.join('%s=%s' % kv for kv in d.items() if kv[0] != 'c'), call_case(x)[0],
                ' > '.join(r for _, r in x['path']) or '(the root)'))
        print('  %6:', ', '.join('%s (soft.gen %d)' % (SIX[f], w) for f, w in c['six']))
        print('  lacking:', dict(missing(c)))


if __name__ == '__main__':
    if sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    elif sys.argv[1] == '--show':
        show_one(sys.argv[2], int(sys.argv[3]))
    else:
        src = open(sys.argv[1]).read()
        for anchor, prt, where in PATCHES:
            assert src.count(anchor) == 1, (anchor, src.count(anchor))
            src = src.replace(anchor, prt + anchor if where == 'b' else anchor + prt)
        open(sys.argv[2], 'w').write(src)
