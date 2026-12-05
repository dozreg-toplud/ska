#!/usr/bin/env python3
"""coldsure.py (track X15, 2026-12-05, TEST ONLY; tally `coldsure.txt`): the statement (H) behind the leaf
`GateLeaves.agree0`, EXECUTED after every poke of histories of real pokes.

(H) At a state reached by `+poke`s, at every key `b` of `nary.cache`: the need of the entry, and the entry of
    `sure.cache` at `b`, are those of a COLD compile at the same tables (`long-ska`, `jets-hot`): `+compile-scc`
    of `b`'s SCC (`+scc-of` on an empty `sccs`) on `*comp-cache` (the `%dire` route of `+compiled-nary`).  And
    every key of `sure.cache` is a key of `nary.cache`.

No earlier check states it: `tabdump.py --hist` compares the whole `sure.cache` between two histories that
compile EVERY key after every poke (so its states are not the states the pokes reach) and against one cold
history of all keys in one order (not a cold compile per key); `gatefields.py` compares the KEYS of `nary` and
`sure` only; `unaryenv.hoon` the entries of direct callees after a whole-subject run; `stable.hoon` never reads
`sure.cache`.

The check (the gate `x15chk`, after every poke): per key `b` of `nary.cache`, the cold compile of `b`'s SCC
(one per SCC, kept while `long-ska` and `jets-hot` are the same nouns: it is a function of them), under
`+mule`; then the need of the `nary.cache` entry against the cold `nary` entry's need, the `sure.cache` entry
(a unit) against the cold one, and the whole straight (information only: rings may differ after a `[%jets ..]`
that settles them, see stable.hoon).  Printed per state:
    [%x15 [hist i step arg] keys sure-keys extra nosure need= sure= whole= cold-compiles crashes code-keys]
  extra    keys of `sure.cache` with no `nary.cache` entry (the second clause of (H): must be 0)
  nosure   keys of `nary.cache` with no `sure.cache` entry
and per difference `[%x15d tag %need|%sure mug warm cold]` (a FINDING of the first rank), per crashed cold
compile `[%x15crash tag mug]`.  `--break` (LIVENESS): the cold compile runs under a `jets-hot` that holds a
driver for the ring of `dec` (sccreal.py's HOT_RING / HOT_NEED; the warm state has none), so the callers of
`dec` must differ; the differences are counted, not printed.

Usage (from formalization/tools/hoon; every Hoon run through heavy.sh):
  coldsure.py --reg OUTDIR HIST,..|SET [--break]
      OUTDIR/lib.hoon: the library with regport.py's tag (a real `[%full sub fol]` pokes the registered sock);
      OUTDIR/test.hoon: regport's prelude (the cases the histories name) and the histories.  A history is a
      list of steps from the state the core is built with:
        [%f n]          `+poke [%full sub fol]` of the registered case n (the boot is `%boot`)
        [%d mono rev]   `+poke [%dire b mono]` at every key of the code table that has no `nary` (mono |) or
                        no `mono` (mono &) entry, in `~(tap in ..)` order or reversed; one state per poke
        [%j on]         `+poke [%jets ..]`: the driver of the ring of `dec` (on &) or none (on |)
        [%a reset]      `+poke [%fast reset ~]`
      HIST names a history of HISTS, SET a group of them (GROUPS).
      heavy.sh 4G env RUNHOON_LIB=OUTDIR/lib.hoon runhoonreg.sh OUTDIR/test.hoon SECS > OUTDIR/out.txt
  coldsure.py --seq SEQDIR OUTDIR [--break]
      the two poke sequences of `tabdump.py --seq SEQDIR` (seq1.hoon, seq2.hoon: 31 runs of up to 6 pokes on
      one state) with the check in place of the histories A and B (no key is compiled but by the pokes);
      OUTDIR/cs1.hoon, cs2.hoon; run with the plain library: heavy.sh 4G runhoonreg.sh OUTDIR/cs1.hoon SECS
  coldsure.py --sum NAME=out.txt ..       the tally (committed: coldsure.txt)
"""
import os, re, sys
from collections import OrderedDict
D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)

HOT = '[[/dec/one/k135 2] [%both [%none ~] [%both [%this ~] [%none ~]]]]'  # sccreal.py HOT_RING, HOT_NEED

CHECK = r'''::  coldsure.py (track X15): the statement (H) after every poke
=/  x15brk=?  BRK
=/  x15hotj=jets-comp
  =>  +:(poke [%jets ~[HOT]])
  jets-hot.state
=/  x15chk
  |=  [tag=* st=_state mem=[lon=* hot=* m=(map (set bell) comp-cache)]]
  ^+  mem
  =/  lon=long-ska  long-ska.st
  =/  hot=jets-comp  ?:(x15brk x15hotj jets-hot.st)
  =?  mem  |(!=(lon.mem lon) !=(hot.mem hot))  [lon hot ~]
  =/  ks=(list bell)  ~(tap in ~(key by nary.cache.st))
  =/  extra=@ud
    %-  lent
    (skip ~(tap in ~(key by sure.cache.st)) |=(k=bell (~(has by nary.cache.st) k)))
  =|  t=[keys=@ud nosure=@ud ned=@ud sur=@ud whole=@ud cold=@ud crash=@ud]
  |-  ^+  mem
  ?~  ks
    ~&  [%x15 tag keys.t ~(wyt by sure.cache.st) extra nosure.t ned.t sur.t whole.t cold.t crash.t ~(wyt by code.lon)]
    mem
  =/  b=bell  i.ks
  =/  scc=(set bell)  -:(scc-of b calls.lon ~)
  =/  got=(unit comp-cache)  (~(get by m.mem) scc)
  =/  new=?  ?=(~ got)
  =?  got  new
    =/  r  (mule |.(+:(compile-scc scc [code jets calls]:lon hot *comp-cache)))
    ?:  ?=(%| -.r)  ~
    `p.r
  =?  m.mem  &(new ?=(^ got))  (~(put by m.mem) scc ?>(?=(^ got) u.got))
  =.  keys.t  +(keys.t)
  =?  cold.t  new  +(cold.t)
  ?~  got
    ~&  [%x15crash tag `@ux`(mug b)]
    $(ks t.ks, crash.t +(crash.t))
  =/  wn=straight  (~(got by nary.cache.st) b)
  =/  cn=(unit straight)  (~(get by nary.u.got) b)
  =/  ws=(unit need-ordered)  (~(get by sure.cache.st) b)
  =/  cs=(unit need-ordered)  (~(get by sure.u.got) b)
  =/  okn=?  &(?=(^ cn) =(need.wn need.u.cn))
  =/  oks=?  =(ws cs)
  ~?  &(!x15brk !okn)  [%x15d tag %need `@ux`(mug b) need.wn ?~(cn ~ `need.u.cn)]
  ~?  &(!x15brk !oks)  [%x15d tag %sure `@ux`(mug b) ws cs]
  %=  $
    ks        t.ks
    nosure.t  ?~(ws +(nosure.t) nosure.t)
    ned.t     ?:(okn +(ned.t) ned.t)
    sur.t     ?:(oks +(sur.t) sur.t)
    whole.t   ?:(&(?=(^ cn) =(wn u.cn)) +(whole.t) whole.t)
  ==
'''

LOOP = r'''=/  x15cs=(map @tas [sub=* fol=^])
  (malt (turn x6tagged |=([nam=@tas sub=* fol=^] [nam sub fol])))
=/  x15hs=(list [nam=@tas steps=(list $%([%f n=@tas] [%d mono=? rev=?] [%j on=?] [%a reset=?] [%x b=bell mono=?]))])
  :~
HISTS
  ==
=/  st0  state
=|  mem=[lon=* hot=* m=(map (set bell) comp-cache)]
|-  ^-  @
?~  x15hs  0
=.  state  st0
=/  hn=@tas  nam.i.x15hs
=/  sts  steps.i.x15hs
=/  i=@ud  0
|-  ^-  @
?~  sts  ^$(x15hs t.x15hs)
?:  ?=(%d -.i.sts)
  =/  ks=(list bell)
    %+  skip  ~(tap in ~(key by code.long-ska.state))
    |=(k=bell ?:(mono.i.sts (~(has by mono.cache.state) k) (~(has by nary.cache.state) k)))
  =?  ks  rev.i.sts  (flop ks)
  $(sts (weld (turn ks |=(k=bell [%x k mono.i.sts])) t.sts))
=/  arg=*
  ?-  -.i.sts
    %f  n.i.sts
    %j  on.i.sts
    %a  reset.i.sts
    %x  [`@ux`(mug b.i.sts) mono.i.sts]
  ==
=/  ovo=*
  ?-  -.i.sts
    %f  =/(c (~(got by x15cs) n.i.sts) [%full sub.c fol.c])
    %j  [%jets ?.(on.i.sts ~ ~[HOT])]
    %a  [%fast reset.i.sts ~]
    %x  [%dire b.i.sts mono.i.sts]
  ==
::  a poke that crashes leaves the state as it was (printed, no check)
=/  r  (mule |.((poke ovo)))
?:  ?=(%| -.r)
  ~&  [%x15poke [hn i -.i.sts arg]]
  $(sts t.sts, i +(i))
=.  state  =>(+.p.r state)
=.  mem  (x15chk [hn i -.i.sts arg] state mem)
$(sts t.sts, i +(i))
'''

# ---- the histories.  A set of regport.py run forward and backward on one state (the same code reached by
# pokes in two orders; a caller compiled before and after its callee's SCC), and the histories of aim 3.
import regport
SETNAMES = ['regsmall', 'soft', 'mean', 'order', 'call', 'mutual', 'mutsoft', 'zero', 'finish', 'sweep', 'later',
            'never', 'unreach']
HISTS = OrderedDict()
GROUPS = OrderedDict()
for s in SETNAMES:
    ns = regport.SETS[s]
    HISTS[s + '-f'] = [('f', 'boot')] + [('f', n) for n in ns]
    HISTS[s + '-r'] = [('f', 'boot')] + [('f', n) for n in reversed(ns)]
    GROUPS[s] = [s + '-f', s + '-r']
GROUPS['sets'] = [h for s in SETNAMES for h in GROUPS[s]]

# The histories of aim 3, built to break (H).  `[('d', mono, rev)]` pokes `%dire` at every key without an entry.
def _f(*ns):
    return [('f', 'boot')] + [('f', n) for n in ns]
F, R = False, True
AIM3 = OrderedDict([
    # (c) a %dire at a member before the %full that covers its SCC: ur3 / ur4 leave the SCC analysed and
    # uncompiled (a call under a cell memo key), %dire compiles it, mx1 / mx2 / xk2 call it directly
    ('dm1', _f('ur3') + [('d', F, F)] + [('f', 'mx1'), ('f', 'mx2')]),
    ('dm2', _f('ur3') + [('d', F, R)] + [('f', 'mx2'), ('f', 'mx1')]),
    ('dm3', _f('ur3') + [('d', R, F)] + [('f', 'mx1'), ('f', 'xd1')]),
    ('dm4', _f('ur4') + [('d', F, F)] + [('f', 'xk2'), ('f', 'xk1')]),
    ('dm5', _f('ur4') + [('d', R, R)] + [('f', 'xk4')]),
    ('dm6', _f('ur3', 'mx1', 'ur4', 'xk2')),
    # (d) callers of one SCC with other knowledges of the subject, in two orders
    ('dk1', _f('xk1', 'xk2', 'xk3', 'xk4', 'xd1', 'mx1', 'xa1', 'dec', 'add')),
    ('dk2', _f('add', 'dec', 'xa1', 'mx1', 'xd1', 'xk4', 'xk3', 'xk2', 'xk1')),
    # (f) an SCC first met as a callee inside another SCC's %may sweep (zz of sw8, sw10), and poked first
    ('dz1', _f('sw8', 'xz8', 'sw10', 'xz10')),
    ('dz2', _f('xz8', 'sw8', 'xz10', 'sw10')),
    ('dz3', _f('sw7', 'sw9', 'xz8', 'sw8') + [('d', R, F)]),
    # (e) X13's `later` (a sure entry that moves between sweeps, keep) with %dire, both orders
    ('dl1', _f('lt1') + [('d', R, F)] + [('f', 'lt2'), ('d', R, R)]),
    ('dl2', _f('lt2', 'lt1') + [('d', F, F)]),
    # jets: dec's ring made hot after its callers were compiled (stale), a %dire at the hot bell, unhot again
    ('dj1', _f('dec', 'add', 'sub') + [('j', R), ('f', 'mul'), ('d', F, F), ('f', 'hj1'), ('j', F), ('f', 'lent'),
                                       ('d', F, F), ('f', 'hj2')]),
    ('dj2', [('f', 'boot'), ('j', R), ('f', 'hj1'), ('f', 'hj2'), ('f', 'add'), ('d', F, F), ('j', F), ('d', F, F),
             ('f', 'dec')]),
    # fast: without and with reset
    ('da1', _f('dec', 'add') + [('a', F), ('f', 'sub'), ('a', R), ('f', 'mul'), ('d', F, F), ('f', 'u1'), ('a', R)]),
    # %dire of the whole-subject kind at every key (+compile-unary at callees)
    ('dd1', _f('u2') + [('d', R, F), ('f', 'u3'), ('d', R, R)]),
])
HISTS.update(AIM3)
GROUPS['aim3'] = list(AIM3)
# Every case of the sets above and of `cold` on ONE state, in two orders, and once with `dec` made hot in the
# middle (callees shared across sets: dec, add, the loop of u7, compiled in many contexts)
_ALL = []
for _s in SETNAMES + ['cold', 'hot']:
    for _n in regport.SETS[_s]:
        if _n not in _ALL:
            _ALL.append(_n)
_H = len(_ALL) // 2
MIX = OrderedDict([
    ('mix-f', _f(*_ALL)),
    ('mix-r', _f(*reversed(_ALL))),
    ('mix-j', _f(*_ALL[:_H]) + [('j', R)] + [('f', n) for n in _ALL[_H:]] + [('j', F), ('d', F, F)]),
])
HISTS.update(MIX)
GROUPS['mix'] = list(MIX)


def step_text(st):
    k = st[0]
    if k == 'f':
        return '[%%f %%%s]' % st[1]
    if k == 'd':
        return '[%%d %s %s]' % ('&' if st[1] else '|', '&' if st[2] else '|')
    if k == 'j':
        return '[%%j %s]' % ('&' if st[1] else '|')
    if k == 'a':
        return '[%%a %s]' % ('&' if st[1] else '|')
    raise Exception(st)


def hist_names(arg):
    out = []
    for a in arg.split(','):
        if a in GROUPS:
            out += GROUPS[a]
        else:
            assert a in HISTS, 'no history %s' % a
            out.append(a)
    return out


def check_text(brk):
    return CHECK.replace('BRK', '&' if brk else '|').replace('HOT', HOT)


def reg(out, arg, brk):
    hs = hist_names(arg)
    names = []
    for h in hs:
        for st in HISTS[h]:
            if st[0] == 'f' and st[1] != 'boot' and st[1] not in names:
                names.append(st[1])
    os.makedirs(out, exist_ok=True)
    lines = []
    for h in hs:
        lines.append('    :-  %%%s\n    :~  %s\n    ==' % (h, '\n        '.join(step_text(s) for s in HISTS[h])))
    txt = (regport.prelude(names) + check_text(brk) +
           LOOP.replace('HISTS', '\n'.join(lines)).replace('HOT', HOT))
    open(os.path.join(out, 'test.hoon'), 'w').write(txt)
    regport.write_lib(out, None)


SEQ_START = '=/  start  state\n|-  ^-  @\n'
SEQ_CUT = '=/  code  code.long-ska.state\n=/  calls  calls.long-ska.state\n'


def seq(sdir, out, brk):
    os.makedirs(out, exist_ok=True)
    for a, b in (('seq1.hoon', 'cs1.hoon'), ('seq2.hoon', 'cs2.hoon')):
        t = open(os.path.join(sdir, a)).read()
        assert t.count(SEQ_START) == 1 and t.count(SEQ_CUT) == 1, a
        t = t.replace(SEQ_START, '=/  start  state\n' + check_text(brk) +
                      '=|  x15mem=[lon=* hot=* m=(map (set bell) comp-cache)]\n|-  ^-  @\n')
        k = t.index(SEQ_CUT)
        t = t[:k] + '=.  x15mem  (x15chk [nam.it c.it i.it] state x15mem)\n$(items t.items)\n'
        open(os.path.join(out, b), 'w').write(t)


# ---- the tally
R_ST = re.compile(r'^\[%x15 \[(.*)\] ([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+) ([\d.]+)(?: ([\d.]+))?\]$')


def num(x):
    return int(x.replace('.', ''))


def cord(n):
    s = b''
    while n:
        s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


STEPS = set(ord(c) for c in 'fdjax')   # the step tags of a reg record (a seq record has a poke index 0..5 there)


def summary(pairs):
    tot = dict(hist=0, states=0, keys=0, ned=0, sur=0, whole=0, extra=0, nosure=0, crash=0, cold=0, diff=0)
    rows = []
    for nm, path in pairs:
        recs = [re.sub(r' \]', ']', re.sub(r'\[ ', '[', r)) for r in regport.records(path)]
        per = OrderedDict()
        ndiff = sum(1 for r in recs if r.startswith('[%x15d '))
        ncr = sum(1 for r in recs if r.startswith('[%x15crash '))
        for r in recs:
            m = R_ST.match(r)
            if not m:
                continue
            parts = m.group(1).replace('[', ' ').replace(']', ' ').split()
            if num(parts[2]) in STEPS:
                h = cord(num(parts[0]))                           # [hist i step arg]
            else:
                h = '%s%d' % (cord(num(parts[0])), num(parts[1]))  # a seq record [group run poke]
            v = [num(m.group(i)) for i in range(2, 11)]
            keys, skeys, extra, nosure, ned, sur, whole, cold, crash = v
            code = num(m.group(11)) if m.group(11) else 0
            p = per.setdefault(h, dict(states=0, keys=0, ned=0, sur=0, whole=0, extra=0, nosure=0, crash=0,
                                       cold=0, last=0, code=0))
            p['states'] += 1; p['keys'] += keys; p['ned'] += ned; p['sur'] += sur; p['whole'] += whole
            p['extra'] += extra; p['nosure'] += nosure; p['crash'] += crash; p['cold'] += cold; p['last'] = keys
            p['code'] = code
        for h, p in per.items():
            rows.append((nm, h, p))
            tot['hist'] += 1
            for k in ('states', 'keys', 'ned', 'sur', 'whole', 'extra', 'nosure', 'crash', 'cold'):
                tot[k] += p[k]
        tot['diff'] += ndiff
        if ncr and not per:
            tot['crash'] += ncr
    return rows, tot


def main(a):
    if a[0] == '--reg':
        reg(a[1], a[2], '--break' in a)
    elif a[0] == '--seq':
        seq(a[1], a[2], '--break' in a)
    elif a[0] == '--sum':
        pairs = [x.split('=', 1) for x in a[1:]]
        rows, tot = summary(pairs)
        print('%-10s %-14s %6s %7s %7s %7s %7s %5s %6s %5s %6s %8s %9s' %
              ('run', 'history', 'states', 'keys', 'need=', 'sure=', 'whole=', 'extra', 'nosure', 'crash',
               'cold', 'end-keys', 'end-code'))
        for nm, h, p in rows:
            print('%-10s %-14s %6d %7d %7d %7d %7d %5d %6d %5d %6d %8d %9d' %
                  (nm, h, p['states'], p['keys'], p['ned'], p['sur'], p['whole'], p['extra'], p['nosure'],
                   p['crash'], p['cold'], p['last'], p['code']))
        print('total: %(hist)d histories, %(states)d states, %(keys)d (state, key) pairs; need equal at %(ned)d, '
              'sure equal at %(sur)d, whole straight equal at %(whole)d; sure keys without nary %(extra)d, nary '
              'keys without sure %(nosure)d; cold compiles %(cold)d, crashed %(crash)d; difference records '
              '%(diff)d' % tot)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
