#!/usr/bin/env python3
"""softcall.py (track K26, 2026-12-04): the conjuncts of `SoftCallOk`
(`lemmas/Compiler/CompRunSoftChain.lean`, the hypothesis of the soft tail call in the class
`SoftChainOk2`) that the compiler can decide by execution, at the soft call of each one-bell
compile of the corpus whose nomm has the shape of the class (the 20 of `softclass.txt`).

  sccreal.py OUT --hint --one                                (the corpus, `tools/hoon/README.md`)
  softcall.py OUT/lib.hoon OUT/lib-k26.hoon OUT/ck.hoon OUT/ck-k26.hoon
  RUNHOON_LIB=OUT/lib-k26.hoon runhoon.sh OUT/ck-k26.hoon 900 > out.txt     (through heavy.sh)
  softcall.py --sum out.txt > tools/hoon/softcall.txt        (reads softclass.txt beside it)

Two prints (raw nouns, a loobean `0` is yes) at every direct call with no memo key that `+run`
compiles at `mono` `|`, and one after each case of the driver:

  [%k26a scc b c done code norin inscc nary sure nosoft]
      BEFORE `(callee-need b-callee)`: mugs of `scc`, of the bell compiled and of the callee;
      the goal is `%done`; `code.long-ska` has the callee (`CodePure`'s entry); `rin` is `~`
      (no entry of `call.cole`: the conjuncts "no ring" and "`call.cole` absent"); the callee
      is in `scc`; `nary.cache.gen` HAS the callee (the only read-only case of `+callee-need`
      for a callee outside `scc`: `NeedRead.nary`); `sure.cache.gen` has it; `soft.gen` is `~`
  [%k26b scc b c sof shape nary sure sureq need-mug sur-mug same]
      AFTER the push of `sof`: `sof`; the nomm is `[%2 [%0 1] [%1 f] ..]`; `nary.cache.gen` and
      `sure.cache.gen` have the callee now; `b-sur` is `(callee-sure b-callee)` (`SureNoun`);
      the mugs of `b-ned` and `b-sur`; `same`: `+callee-need` returned the `cache` it got
      (`cache.gen` is the noun it was at `%k26a`; a miss compiles the callee and changes it)
  [%k26e entries]
      after each case: `[mug-of-bell mug-of-need has-sure mug-of-sure]` of every key of
      `nary.cache` (what the table's `env` reads: `env.need c`, `env.sure c`)

`SoftCallOk env cod ctx E msup f c` asks, for the callee `c`: `CodePure` (code), `env.ring c = ~`
and the `call.cole` entry absent (norin), `env.need c = some nb` and, AT EVERY REST WITH `E`,
`NeedRead ctx x c nb` (for `c` outside `scc`: nary at `%k26a`; the need read is the table's:
need-mug against `%k26e`), `SureNoun env c x` (sureq; sur-mug against `%k26e`), and
`env.sof .. = true` with the pill's push `&` (sof).
"""
import os, re, sys, resource

resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
D = os.path.dirname(os.path.abspath(__file__))

A_ANCHOR = '''      =^  b-ned=need-ordered  gen
        ::  persistent memoization: always %csm
        ::
        ?:  ?=([~ ^] key)  [this+~ gen]
        (callee-need b-callee)
'''
A_PRINT = '''      =/  k26-cache  cache.gen
      ~?  &(!mono ?=(~ key))
        ^-  *
        :*  %k26a  (mug scc)  (mug b)  (mug b-callee)
            ?=(%done -.goal)
            (~(has by code.long-ska) b-callee)
            ?=(~ rin)
            (~(has in scc) b-callee)
            (~(has by nary.cache.gen) b-callee)
            (~(has by sure.cache.gen) b-callee)
            ?=(~ soft.gen)
        ==
'''
B_ANCHOR = '''      =/  sof=?
        ?&  ?=(~ key)
            !(sound (made p.nomm sup) b-ned)
            ?|  (need-soft b-ned b-sur less.b-callee)
                (hinted p.nomm code.long-ska)
                (hinted q.nomm code.long-ska)
            ==
        ==
'''
B_PRINT = '''      ~?  &(!mono ?=(~ key))
        ^-  *
        :*  %k26b  (mug scc)  (mug b)  (mug b-callee)
            sof
            &(=([%0 1] p.nomm) =(%1 -.q.nomm))
            (~(has by nary.cache.gen) b-callee)
            (~(has by sure.cache.gen) b-callee)
            =(b-sur (callee-sure b-callee))
            (mug b-ned)
            (mug b-sur)
            =(k26-cache cache.gen)
        ==
'''
E_ANCHOR = '$(cases t.cases)\n'
E_PRINT = '''~&  ^-  *
    :-  %k26e
    %+  turn  ~(tap by nary.cache.state)
    |=  [k=bell s=straight]
    =/  u  (~(get by sure.cache.state) k)
    [(mug k) (mug need.s) ?=(^ u) ?~(u 0 (mug u.u))]
'''

if sys.argv[1] != '--sum':
    src = open(sys.argv[1]).read()
    assert src.count(A_ANCHOR) == 1, src.count(A_ANCHOR)
    assert src.count(B_ANCHOR) == 1, src.count(B_ANCHOR)
    src = src.replace(A_ANCHOR, A_PRINT + A_ANCHOR).replace(B_ANCHOR, B_ANCHOR + B_PRINT)
    open(sys.argv[2], 'w').write(src)
    ck = open(sys.argv[3]).read()
    assert ck.count(E_ANCHOR) == 1, ck.count(E_ANCHOR)
    open(sys.argv[4], 'w').write(ck.replace(E_ANCHOR, E_PRINT + E_ANCHOR))
    sys.exit(0)

src = open(os.path.join(D, 'sccreal.py')).read()
_argv = sys.argv
sys.argv = ['x', '--none']
exec(src[:src.index("\nif sys.argv[1] ==")])
sys.argv = _argv

# the 22 one-bell compiles with a soft event and whether each has the shape of the class
member = {}
for l in open(os.path.join(D, 'softclass.txt')):
    m = re.match(r'(\S+)\s+(\d+)\s+(member|NOT)', l)
    if m:
        member[(m.group(1), int(m.group(2)))] = m.group(3) == 'member'

yes = lambda v: v == 0
case = None
calls = {}          # (case, b) -> list of [a-record, b-record]
table = {}          # case -> {mug of bell: (mug need, has sure, mug sure)}
exits = [l.strip() for l in open(sys.argv[2]) if l.startswith('exit ')]
for e in records(sys.argv[2]):
    if not isinstance(e, tuple) or isinstance(e[0], tuple):
        continue
    tag = cord(e[0])
    if tag == 'case':
        case = cord(e[1])
    elif tag in ('k26a', 'k26b'):
        v = []
        x = e[1]
        while isinstance(x, tuple):
            v.append(x[0]); x = x[1]
        v.append(x)
        if tag == 'k26a':
            calls.setdefault((case, v[1]), []).append([v, None])
        else:
            # the calls of one run nest (a miss compiles the callee inside): the print `b` closes
            # the last open print `a` of the same caller and callee
            open_ = [r for r in calls[(case, v[1])] if r[1] is None and r[0][2] == v[2]]
            open_[-1][1] = v
    elif tag == 'k26e':
        t = {}
        x = e[1]
        while isinstance(x, tuple):
            k, (nd, (hs, su)) = x[0]
            t[k] = (nd, yes(hs), su)
            x = x[1]
        table[case] = t

print('softcall.py --sum: the decidable conjuncts of `SoftCallOk` at the soft call of each one-bell')
print('compile of the corpus with a nomm of the shape of `SoftChainOk2 .. true ..` (softclass.txt)')
print('run: %s' % ', '.join(exits))
print()
print('Per compile (case, mug of the bell) and per keyless direct call that `+run` compiled at')
print('`mono` `|` with `sof` `&` (the soft call), `&` is yes:')
print('  done   the goal is %done')
print('  shape  the nomm is [%2 [%0 1] [%1 f] ..]')
print('  code   `code.long-ska` has the callee                       (CodePure: the entry)')
print('  norin  no entry of `call.cole` at the callee                (no ring; `call.cole` absent)')
print('  inscc  the callee is a member of `scc`')
print('  HIT    `nary.cache` has the callee BEFORE `+callee-need`    (NeedRead.nary at that rest)')
print('  same   `+callee-need` returned the cache it got            (a read, not a compile)')
print('  need   the need read is the one of `nary.cache` after the case     (env.need c)')
print('  sureq  `b-sur` is `(callee-sure b-callee)`, read after `+callee-need`')
print('  sure   .. and is the entry of `sure.cache` after the case, or `[%none ~]` with none (SureNoun)')
print('  nosoft `soft.gen` is `~` when the call is compiled')
print()
NAMES = ['done', 'shape', 'code', 'norin', 'inscc', 'HIT', 'same', 'need', 'sureq', 'sure', 'nosoft']
print('%-5s %10s  %10s  %s' % ('case', 'bell', 'callee', ' '.join('%-6s' % n for n in NAMES)))
NONE_MUG = None
tot = {n: 0 for n in NAMES}
nsoft = 0
ncomp = 0
other = 0
for key in member:
    if not member[key]:
        continue
    ncomp += 1
    rs = [r for r in calls.get(key, []) if r[1] is not None and yes(r[1][3])]
    other += len([r for r in calls.get(key, []) if r[1] is not None and not yes(r[1][3])])
    if not rs:
        print('%-5s %10d  NO SOFT CALL PRINTED' % key)
    for a, b in rs:
        nsoft += 1
        t = table[key[0]].get(a[2])
        row = dict(done=yes(a[3]), shape=yes(b[4]), code=yes(a[4]), norin=yes(a[5]), inscc=yes(a[6]),
                   HIT=yes(a[7]), same=yes(b[10]), need=t is not None and t[0] == b[8], sureq=yes(b[7]),
                   sure=t is not None and ((t[1] and t[2] == b[9]) or (not t[1] and not yes(b[6]))),
                   nosoft=yes(a[9]))
        for n in NAMES:
            tot[n] += row[n]
        print('%-5s %10d  %10d  %s' % (key[0], key[1], a[2], ' '.join('%-6s' % ('&' if row[n] else '|') for n in NAMES)))
print()
print('compiles of the class: %d; soft calls printed at them: %d (each compile runs `+run` once per'
      % (ncomp, nsoft))
print('evaluation; a dump with both evaluations of runhoon.sh is halved by `records`); keyless direct')
print('calls with `sof` `|` at them: %d' % other)
for n in NAMES:
    print('  %-6s & at %d of %d' % (n, tot[n], nsoft))
