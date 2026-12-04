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
  [%k30p scc b c pure goal noneq drop]
      (track K30) BEFORE the test of the drop (line 3966): `callee-pure`, the tag of the goal,
      `(none-equivalent laz.goal)` at a `%next` goal (`|` at another), and the test itself.  A
      dropped call prints `%k30p` and neither `%k26a` nor `%k26b`.
  [%k26e entries]
      after each case: `[mug-of-bell mug-of-need has-sure mug-of-sure]` of every key of
      `nary.cache` (what the table's `env` reads: `env.need c`, `env.sure c`)

`SoftCallOk env cod ctx E msup f c` asks, for the callee `c`: `CodePure` (code), `env.ring c = ~`
and the `call.cole` entry absent (norin), `env.need c = some nb` and, AT EVERY REST WITH `E`,
`NeedRead ctx x c nb` (for `c` outside `scc`: nary at `%k26a`; the need read is the table's:
need-mug against `%k26e`), `SureNoun env c x` (sureq; sur-mug against `%k26e`), and
`env.sof .. = true` with the pill's push `&` (sof).

Track K31 (2026-12-04, LEDGER 10.3 F7): `SoftCallOk` is THROUGH THE CALLEE'S RING now
(`RinOkN (env.ring c)`, `CallNounMTG .. (env.ring c)` with `RinAt`), and the form above is its
instance `softCallOk_of_noRing`.  A fourth print, at every keyless direct call that `+run`
compiles, at EITHER `mono`, after the push of `sof`:

  [%k31r scc b c mono sof ring rnok nohot softeq done shape code inscc sureq same pure hit]
      `mono`; `sof`; the callee HAS an entry of `call.cole` (`rin` is `[~ u]`); `rnok`: `rin` is
      `~` or `[~ path axe]` with `path` a null-terminated list of atoms and `axe` an atom
      (`RinOkN`: `RingNoun u`); `nohot`: `?~(rin & !(~(has by jets-hot) u.rin))` (the second
      clause of `RinAt`; the first, "the `call.cole` entry is the unit `rin`", is how the Hoon
      gets `rin`); `softeq`: `soft.gen` after `+callee-need` is the noun it was before
      (`x0.soft = x.soft`); the goal is `%done`; the nomm is `[%2 [%0 1] [%1 f] ..]`; the code
      entry; the callee is in `scc`; `b-sur` is `(callee-sure b-callee)` read AFTER
      `+callee-need` (`CallNounMTG.sure`); `same`: `+callee-need` returned the cache it got;
      `callee-pure`; `hit`: `nary.cache` had the callee BEFORE `+callee-need`.

  sccreal.py OUT1 --pess-fast ; sccloop.py OUT2 --ring         (the two corpora with registered gates)
  softcall.py OUTi/lib.hoon OUTi/lib-k31.hoon OUTi/ck.hoon OUTi/ck-k31.hoon
  RUNHOON_LIB=OUTi/lib-k31.hoon runhoon.sh OUTi/ck-k31.hoon 900 > outi.txt     (through heavy.sh)
  softcall.py --ring pess-fast=out1.txt ring=out2.txt > tools/hoon/softcallring.txt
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
      =/  k31-soft  soft.gen
      =/  k31-hit=?  (~(has by nary.cache.gen) b-callee)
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
P_ANCHOR = '''      =/  callee-pure=?  pure:(~(got by code.long-ska) b-callee)
      ?:  &(callee-pure ?=(%next -.goal) (none-equivalent laz.goal))
'''
P_HEAD = P_ANCHOR.split('\n')[0] + '\n'
P_PRINT = '''      ~?  &(!mono ?=(~ key))
        ^-  *
        :*  %k30p  (mug scc)  (mug b)  (mug b-callee)
            callee-pure
            -.goal
            ?:(?=(%next -.goal) (none-equivalent laz.goal) |)
            &(callee-pure ?=(%next -.goal) (none-equivalent laz.goal))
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
# track K31: one more print after `%k26b`, at either `mono`
R_PRINT = '''      =/  k31-rin=*  rin
      ~?  ?=(~ key)
        ^-  *
        :*  %k31r  (mug scc)  (mug b)  (mug b-callee)
            mono
            sof
            ?=(^ rin)
            ?@  k31-rin  =(~ k31-rin)
            ?&  =(~ -.k31-rin)
                ?=([* @] +.k31-rin)
                =/  p=*  +<.k31-rin
                |-  ^-  ?
                ?@  p  =(~ p)
                &(?=(@ -.p) $(p +.p))
            ==
            ?~(rin & !(~(has by jets-hot) u.rin))
            =(k31-soft soft.gen)
            ?=(%done -.goal)
            &(=([%0 1] p.nomm) =(%1 -.q.nomm))
            (~(has by code.long-ska) b-callee)
            (~(has in scc) b-callee)
            =(b-sur (callee-sure b-callee))
            =(k26-cache cache.gen)
            callee-pure
            k31-hit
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

if sys.argv[1] not in ('--sum', '--ring'):
    src = open(sys.argv[1]).read()
    assert src.count(A_ANCHOR) == 1, src.count(A_ANCHOR)
    assert src.count(B_ANCHOR) == 1, src.count(B_ANCHOR)
    assert src.count(P_ANCHOR) == 1, src.count(P_ANCHOR)
    src = src.replace(A_ANCHOR, A_PRINT + A_ANCHOR).replace(B_ANCHOR, B_ANCHOR + B_PRINT + R_PRINT)
    src = src.replace(P_ANCHOR, P_HEAD + P_PRINT + P_ANCHOR[len(P_HEAD):])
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

yes = lambda v: v == 0

if _argv[1] == '--ring':
    # Track K31: the conjuncts of `SoftCallOk` (through the ring) at every soft call of `+run` to a
    # REGISTERED bell (I18's column d-soft of `sweepleaf.txt`: the soft TEST at either `mono`)
    RN = ['mono|', 'shape', 'code', 'rnok', 'nohot', 'need', 'softeq', 'sureq', 'sof', 'cls']
    print('softcall.py --ring: the conjuncts of `SoftCallOk` (lemmas/Compiler/CompRunSoftChain.lean, since')
    print('track K31 through the callee\'s ring) at every keyless direct call that `+run` compiles with the')
    print('soft test `&` to a callee WITH an entry of `call.cole` (LEDGER 10.3 F7; I18\'s column d-soft).')
    print()
    print('The record is asked at a soft CALL: `mono` `|` (at `mono` `&`, in `+compiled-mono`, the test `sof` is')
    print('computed but `+soft-new` is not run: lines 4036 to 4045 of the Hoon).  Columns, `&` is yes:')
    print('  mono|  `mono` is `|`: a soft call (`+soft-new` runs), an INSTANCE of the record')
    print('  shape  the nomm is [%2 [%0 1] [%1 f] ..]                     (the class asks the record there)')
    print('  code   `code.long-ska` has the callee                        (CodePure: the entry)')
    print('  rnok   `rin` is `[~ path axe]`, a ring noun                  (RinOkN (env.ring c))')
    print('  nohot  the ring has no entry of `jets-hot`                   (RinAt; its `call.cole` clause is the read of `rin`)')
    print('  need   `+callee-need` returned (the print stands after it)   (env.need c = some nb; CallNounMTG.need)')
    print('  softeq `soft.gen` after `+callee-need` is what it was before (x0.soft = x.soft)')
    print('  sureq  `b-sur` is `(callee-sure b-callee)` after `+callee-need` (CallNounMTG.sure)')
    print('  sof    the push of `sof` is `&`                              (env.sof .. = true; CallNounMTG.sof at SOF = &)')
    print('  cls    the goal is %done, or the callee is not pure          (the clause of `SoftChainOk2` beside the record)')
    print('and, not conjuncts: done (the goal is %done), inscc (the callee is a member of `scc`), hit (`nary.cache`')
    print('had the callee before `+callee-need`), same (`+callee-need` returned the cache it got), pure (`callee-pure`).')
    print()
    hdr = '%-10s %-10s %10s  %10s  %s | %-4s %-5s %-4s %-4s %-4s' % (
        'corpus', 'case', 'bell', 'callee', ' '.join('%-6s' % n for n in RN), 'done', 'inscc', 'hit', 'same', 'pure')
    print(hdr)
    amp = lambda t: '&' if t else '|'
    tot = {n: 0 for n in RN}
    n_all = n_inst = n_reg = n_sofany = n_calls = n_done = n_in = n_miss = 0
    notinst = []
    for arg in _argv[2:]:
        name, path = arg.split('=', 1)
        case = None
        ex = [l.strip() for l in open(path) if l.startswith('exit ')]
        for e in records(path):
            if not isinstance(e, tuple) or isinstance(e[0], tuple):
                continue
            tag = cord(e[0])
            if tag == 'case':
                case = cord(e[1])
            if tag != 'k31r':
                continue
            v = []
            x = e[1]
            while isinstance(x, tuple):
                v.append(x[0]); x = x[1]
            v.append(x)
            (S, b, c, mono, sof, ring, rnok, nohot, softeq, done, shape, code, inscc, sureq, same, pure, hit) = v
            n_calls += 1
            n_sofany += yes(sof)
            n_reg += yes(ring)
            if not (yes(ring) and yes(sof)):
                continue
            n_all += 1
            row = {'mono|': not yes(mono), 'shape': yes(shape), 'code': yes(code),
                   'rnok': yes(rnok), 'nohot': yes(nohot), 'need': True, 'softeq': yes(softeq),
                   'sureq': yes(sureq), 'sof': yes(sof), 'cls': yes(done) or not yes(pure)}
            inst = row['mono|']
            n_inst += inst
            if inst:
                for n in RN:
                    tot[n] += row[n]
            else:
                notinst.append((name, case, b, c))
            print('%-10s %-10s %10d  %10d  %s | %-4s %-5s %-4s %-4s %-4s' % (
                name, case, b, c, ' '.join('%-6s' % amp(row[n]) for n in RN),
                amp(yes(done)), amp(yes(inscc)), amp(yes(hit)), amp(yes(same)), amp(yes(pure))))
            n_done += inst and yes(done); n_in += inst and yes(inscc); n_miss += inst and not yes(same)
        print('  (%s: %s)' % (name, ', '.join(ex)))
    print()
    print('keyless direct calls of `+run` in the corpora: %d; with the soft test `&`: %d; to a callee with a'
          % (n_calls, n_sofany))
    print('`call.cole` entry: %d; both (the rows above): %d' % (n_reg, n_all))
    print('of the %d, at `mono` `|` (soft CALLS, instances of the record): %d; at `mono` `&` (no `+soft-new`): %d'
          % (n_all, n_inst, n_all - n_inst))
    print('at the %d instances:' % n_inst)
    for n in RN:
        print('  %-6s & at %d of %d' % (n, tot[n], n_inst))
    print('of the %d instances: under %%done %d; the callee a member of `scc` %d; `+callee-need` compiled the'
          % (n_inst, n_done, n_in))
    print('callee (a miss of `nary.cache`: the rest changes, `soft.gen` does not) %d' % n_miss)
    sys.exit(0)

# the 22 one-bell compiles with a soft event and whether each has the shape of the class
member = {}
for l in open(os.path.join(D, 'softclass.txt')):
    m = re.match(r'(\S+)\s+(\d+)\s+(member|NOT)', l)
    if m:
        member[(m.group(1), int(m.group(2)))] = m.group(3) == 'member'

case = None
calls = {}          # (case, b) -> list of [a-record, b-record]
pur = {}            # (case, b) -> list of p-records (track K30)
table = {}          # case -> {mug of bell: (mug need, has sure, mug sure)}
exits = [l.strip() for l in open(sys.argv[2]) if l.startswith('exit ')]
for e in records(sys.argv[2]):
    if not isinstance(e, tuple) or isinstance(e[0], tuple):
        continue
    tag = cord(e[0])
    if tag == 'case':
        case = cord(e[1])
    elif tag in ('k26a', 'k26b', 'k30p'):
        v = []
        x = e[1]
        while isinstance(x, tuple):
            v.append(x[0]); x = x[1]
        v.append(x)
        if tag == 'k30p':
            pur.setdefault((case, v[1]), []).append(v)
        elif tag == 'k26a':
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

# Track K30: the clause of `SoftChainOk2` at a soft call under a goal that is not `%done` asks
# `env.pure c = false` (the call is then never dropped, `crdDrop`).  Every keyless direct call of
# each of the 22 one-bell compiles with a soft event, members of the class or not:
print()
print('Track K30, the purity of the callee and the test of the drop (line 3966) at every keyless')
print('direct call that `+run` compiled at `mono` `|`, at ALL the one-bell compiles with a soft event')
print('(softclass.txt; `class` is its verdict):')
print('  pure   `pure:(~(got by code.long-ska) b-callee)`               (env.pure c)')
print('  goal   the tag of the goal')
print('  noneq  `(none-equivalent laz.goal)` at a `%next` goal, `|` at another')
print('  drop   the test of the drop: the call is DROPPED               (crdDrop (env.pure c) goal)')
print('  sof    `sof` at the call, `-` when the call is dropped (no push of `sof`)')
print('  K27    the clause K27 wrote holds: the goal is %done, or the callee is not pure')
print()
print('%-5s %10s  %10s  %-6s %-5s %-5s %-5s %-5s %-4s %s' % ('case', 'bell', 'callee', 'class', 'pure', 'goal', 'noneq', 'drop', 'sof', 'K27'))
amp = lambda t: '&' if t else '|'
np = npure = ndrop = nk27 = nnd = 0
out_pure = 0
for key in member:
    ps = pur.get(key, [])
    if not ps:
        print('%-5s %10d  NO DIRECT CALL PRINTED' % key)
    for v in ps:
        sofs = sorted({amp(yes(r[1][3])) for r in calls.get(key, []) if r[1] is not None and r[0][2] == v[2]})
        done = cord(v[4]) == 'done'
        k27 = done or not yes(v[3])
        np += 1; npure += yes(v[3]); ndrop += yes(v[6]); nk27 += k27; nnd += not done
        out_pure += (not member[key]) and yes(v[3])
        print('%-5s %10d  %10d  %-6s %-5s %-5s %-5s %-5s %-4s %s' % (
            key[0], key[1], v[2], 'member' if member[key] else 'NOT', amp(yes(v[3])), cord(v[4]), amp(yes(v[5])),
            amp(yes(v[6])), ''.join(sofs) or '-', amp(k27)))
print()
print('keyless direct calls at the %d compiles: %d; under a goal that is not %%done: %d' % (len(member), np, nnd))
print('  the callee is pure: %d of %d (at the compiles outside the class: %d)' % (npure, np, out_pure))
print('  the call is dropped: %d of %d' % (ndrop, np))
print('  the clause of K27 (goal %%done, or callee not pure) holds: %d of %d' % (nk27, np))

print()
print('The conjuncts of the first table at the soft calls of the compiles OUTSIDE the class (track K30):')
print('%-5s %10s  %10s  %s' % ('case', 'bell', 'callee', ' '.join('%-6s' % n for n in NAMES)))
for key in member:
    if member[key]:
        continue
    for a, b in [r for r in calls.get(key, []) if r[1] is not None and yes(r[1][3])]:
        t = table[key[0]].get(a[2])
        row = dict(done=yes(a[3]), shape=yes(b[4]), code=yes(a[4]), norin=yes(a[5]), inscc=yes(a[6]),
                   HIT=yes(a[7]), same=yes(b[10]), need=t is not None and t[0] == b[8], sureq=yes(b[7]),
                   sure=t is not None and ((t[1] and t[2] == b[9]) or (not t[1] and not yes(b[6]))),
                   nosoft=yes(a[9]))
        print('%-5s %10d  %10d  %s' % (key[0], key[1], a[2], ' '.join('%-6s' % ('&' if row[n] else '|') for n in NAMES)))
