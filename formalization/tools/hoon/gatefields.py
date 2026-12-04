#!/usr/bin/env python3
"""gatefields.py (track X1, 2026-12-04; LEDGER 10.2 rows 7, 9, 10): the fields of the gate record
`GateRest8` / `GateRestH` (`lemmas/Glue/UnaryGate8.lean`) that execution can state, at REACHED
states, and `+sound-far` of the table before and after a step, pointwise.

  gatefields.py OUTDIR --set seq|staged|stable|fast|pess [--break]
  gatefields.py OUTDIR --cases FILE [--break]     the cases (`=/  cases=(list [nam every steps])`)
      from a file (track X3: `regcorpus.py --gatefields-cases`, whose first step pokes
      `hoon-fol`; that driver is run with runhoonreg.sh)
  RUNHOON_LIB=OUTDIR/lib.hoon runhoon.sh OUTDIR/ck.hoon 3000 > out.txt
  gatefields.py --sum out.txt [out2.txt ..]

The cases and steps are those of ringmove.py.  After every step, with `lon` the `long-ska` and
`ca1` the cache the step leaves (`sccs` after `+scc-of` of the key, as the poke does), at EVERY key
`b` of the code table, `+compile-scc-in` on `b`'s SCC is run under `+mule` from three caches: `%s`
the state's, `%b` the state's without the members of the SCC in `nary`, `sure`, `inl` (the cache a
`[%jets ..]` poke leaves after it drops them), `%e` the empty cache with the state's `sccs` (the
cache a `%fast` poke leaves).  With `ca` the cache it returns:
  csi     it returns                                            (the field `csi`: `∃ NM CA`)
  agree   `nary.ca` and `sure.ca` have the same keys            (`AgreeE`: every `nary` key has a `sure` entry and back)
  closed  every key of `nary.ca` has an `sccs.ca` entry whose members are all keys of `nary.ca`  (`rest`: `NaryClosed`)
  sccs    `sccs.ca` is the `sccs` it started with               (`rest`: `RInl`, the cache is `cacheN NR MO SC0 INL SU`)
  inl     every `inl` entry it started with is unchanged        (`rest`: `RInl`, an entry is absent or the nomm)
  dec     `mono.ca` is the `mono` it started with               (`dec`: `CacheDec`, `slot? 6 CA = MO0`)
  [%xg case step kind cache keys csi agree closed sccs inl dec]     the keys that pass each
`ana` (`CodeAna`), per state: every direct callee of the nomm of every code entry (a superset of
`sfBells`) has a code entry, and the trap bell of every `%mean`:
  [%xa case step kind entries ok]
Rows 9 and 10 DIRECTLY (`SndFrame`: `+sound` of the new table answers as that of the old one where
the compiles of an old bell ask it): for every key of the table BEFORE the step, every sub-nomm
(the first 60) of its table nomm and of its `+inlined` nomm, and 8 needs of depth 1 and 2,
`(sound-far n ned code 3)` on the old code table against the new one:
  [%xs case step kind keys queries yes differ]

Row 13 (`CalleeNeedsAlloc`), beyond ordalloc.hoon (whose cases have no pessimized entry): the two
asserts of `+need-ord-alloc-regs` on every need of `nary.cache` and `mono.cache` of every state and
of `nary` after every `%e` compile (the sets hold 22 + 6 bells whose entry is `need-pessimized`):
  [%xo case step needs parts bad]

`--break` (LIVENESS): `%s` starts from the state's cache without the `sure` entry of the key
(`agree` must fail where the SCC is cached), and the new table of the `+sound-far` comparison has
every nomm replaced by `[%1 0]` (a query through a direct call must change).
"""
import os, re, sys

D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)
import softrun as SR
import ringmove as RM

DRIVER = r'''
=/  brk=?  BRKHERE
=/  subs
  |=  n=nomm
  ^-  (list nomm)
  =|  out=(list nomm)
  |-  ^-  (list nomm)
  =.  out  [n out]
  ?-    n
      [^ *]      $(n +.n, out $(n -.n))
      [%0 *]     out
      [%1 *]     out
      [%2 *]     $(n q.n, out $(n p.n))
      [%3 *]     $(n p.n)
      [%4 *]     $(n p.n)
      [%5 *]     $(n q.n, out $(n p.n))
      [%6 *]     $(n r.n, out $(n q.n, out $(n p.n)))
      [%7 *]     $(n q.n, out $(n p.n))
      [%10 *]    $(n q.n, out $(n q.p.n))
      [%11 *]    ?@  p.n  $(n q.n)
                 $(n q.n, out $(n q.p.n))
      [%12 *]    $(n q.n, out $(n p.n))
      [%mean *]  $(n q.n, out $(n p.n))
  ==
::  the bells a nomm calls directly, and the trap bells of its %mean
=/  bells
  |=  n=nomm
  ^-  (list bell)
  =/  l=(list nomm)  (subs n)
  =|  out=(list bell)
  |-  ^-  (list bell)
  ?~  l  out
  ?:  ?=([%2 * * ~ *] i.l)  $(l t.l, out [b.u.info.i.l out])
  ?:  ?=([%mean *] i.l)  $(l t.l, out [b.i.l out])
  $(l t.l)
=/  neds=(list need-ordered)
  =/  t=need-ordered  [%this ~]
  =/  z=need-ordered  [%none ~]
  :~  [t t]  [%both t t]  [[t t] t]  [t [t t]]
      [%both [t t] z]  [[%both t t] [t z]]  [z [t t]]  [[z t] z]
  ==
::  the two asserts of +need-ord-alloc-regs, and: a [%none ~] part under a cell
=/  okn
  |=  d=need-ordered
  ^-  ?
  ?-  -.d
    %none  &
    %this  &
    ^      &(!&(=([%none ~] -.d) =([%none ~] +.d)) $(d -.d) $(d +.d))
    %both  &(!&(=([%none ~] h.d) =([%none ~] t.d)) $(d h.d) $(d t.d))
  ==
=/  prt
  |=  d=need-ordered
  ^-  ?
  ?-  -.d
    %none  |
    %this  |
    ^      |(=([%none ~] -.d) =([%none ~] +.d) $(d -.d) $(d +.d))
    %both  |(=([%none ~] h.d) =([%none ~] t.d) $(d h.d) $(d t.d))
  ==
~&  :*  %xlive
        (okn [[%none ~] [%none ~]])
        (okn [[%this ~] %both [%none ~] [%none ~]])
        (okn [[%this ~] [%none ~]])
    ==
=/  st0  state
|-  ^-  @
?~  cases  ~&([%xdone ~] 0)
=.  state  st0
=/  nam=@tas  nam.i.cases
~&  [%xcase nam]
=/  steps=(list step)  steps.i.cases
=/  n=@ud  0
|-  ^-  @
?~  steps  ^$(cases t.cases)
=/  c=step  i.steps
=/  lon0=long-ska  long-ska.state
=.  state
  ?-    -.c
      %u
    =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
      (ska-poke [[| ~] ?>(?=(^ fol.c) fol.c)] long-ska.state ~(key by jets-hot.state))
    =^  scc=(set bell)  sccs.cache.state
      (scc-of func calls.long-ska.state sccs.cache.state)
    =^  raw=straight  cache.state  (compiled-mono func scc)
    state
  ::
      %k
    =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
      %:  ska-poke
        [`sock`[[& |] [sub.c 0]] ?>(?=(^ fol.c) fol.c)]
        long-ska.state
        ~(key by jets-hot.state)
      ==
    =^  scc=(set bell)  sccs.cache.state
      (scc-of func calls.long-ska.state sccs.cache.state)
    =^  raw=straight  cache.state  (compiled-mono func scc)
    state
  ::
      %j
    =^  p=prod  ..poke  (poke [%jets ~])
    state
  ::
      %f
    =^  p=prod  ..poke  (poke [%full sub.c fol.c])
    state
  ::
      %a
    =^  p=prod  ..poke  (poke [%fast r.c p.c])
    state
  ==
=/  lon=long-ska  long-ska.state
=/  ks=(list bell)  ~(tap in ~(key by code.lon))
::  the fields of the gate record, from three caches
=/  d0=@
  =/  vs=(list ?(%s %b %e))  ~[%s %b %e]
  |-  ^-  @
  ?~  vs  0
  =/  l=(list bell)  ks
  =|  t=[keys=@ud csi=@ud agree=@ud closed=@ud sccs=@ud inl=@ud dec=@ud]
  |-  ^-  @
  ?~  l
    ~&  [%xg nam n -.c i.vs keys.t csi.t agree.t closed.t sccs.t inl.t dec.t]
    ^$(vs t.vs)
  =/  b=bell  i.l
  =/  so  (scc-of b calls.lon sccs.cache.state)
  =/  scc=(set bell)  -.so
  =/  ca1=comp-cache  cache.state(sccs sccs.so)
  =.  ca1
    ?-    i.vs
        %s  ?.(brk ca1 ca1(sure (~(del by sure.ca1) b)))
        %e  =/(e=comp-cache *comp-cache e(sccs sccs.ca1))
        %b
      =/  ms=(list bell)  ~(tap in scc)
      |-  ^-  comp-cache
      ?~  ms  ca1
      %=  $
        ms    t.ms
        ca1   %=  ca1
                nary  (~(del by nary.ca1) i.ms)
                sure  (~(del by sure.ca1) i.ms)
                inl   (~(del by inl.ca1) i.ms)
              ==
      ==
    ==
  =.  keys.t  +(keys.t)
  =/  r  (mule |.((compile-scc-in scc [code jets calls]:lon *jets-comp ca1)))
  ?:  ?=(%| -.r)
    ~&  [%xcrash nam n i.vs `@ux`(mug b)]
    $(l t.l)
  =/  ca=comp-cache  cache.p.r
  =/  d9=@
    ?.  ?=(%e i.vs)  0
    =/  ss=(list straight)  ~(val by nary.ca)
    =|  [tot=@ud par=@ud bad=@ud]
    |-  ^-  @
    ?~  ss
      ~&  [%xo nam n tot par bad]
      0
    %=  $
      ss   t.ss
      tot  +(tot)
      par  ?:((prt need.i.ss) +(par) par)
      bad  ?:((okn need.i.ss) bad +(bad))
    ==
  =.  csi.t  +(csi.t)
  =?  agree.t  =(~(key by nary.ca) ~(key by sure.ca))  +(agree.t)
  =?  closed.t
      %+  levy  ~(tap in ~(key by nary.ca))
      |=  k=bell
      =/  s  (~(get by sccs.ca) k)
      ?~  s  |
      (levy ~(tap in u.s) |=(m=bell (~(has by nary.ca) m)))
    +(closed.t)
  =?  sccs.t  =(sccs.ca sccs.ca1)  +(sccs.t)
  =?  inl.t
      (levy ~(tap by inl.ca1) |=([k=bell v=nomm] =(`v (~(get by inl.ca) k))))
    +(inl.t)
  =?  dec.t  =(mono.ca mono.ca1)  +(dec.t)
  $(l t.l)
::  row 13: the needs of the state's caches
=/  d8=@
  =/  ss=(list straight)  (weld ~(val by nary.cache.state) ~(val by mono.cache.state))
  =|  [tot=@ud par=@ud bad=@ud]
  |-  ^-  @
  ?~  ss
    ~&  [%xo nam n tot par bad]
    0
  %=  $
    ss   t.ss
    tot  +(tot)
    par  ?:((prt need.i.ss) +(par) par)
    bad  ?:((okn need.i.ss) bad +(bad))
  ==
::  the code table
=/  d1=@
  =/  es=(list [b=bell e=code-entry])  ~(tap by code.lon)
  =|  [tot=@ud ok=@ud]
  |-  ^-  @
  ?~  es
    ~&  [%xa nam n -.c tot ok]
    0
  =/  good=?  (levy (bells nomm.e.i.es) |=(k=bell (~(has by code.lon) k)))
  $(es t.es, tot +(tot), ok ?:(good +(ok) ok))
::  +sound-far on the old table against the new one, at the old keys
=/  d2=@
  =/  cod1=_code.lon
    ?.  brk  code.lon
    (~(run by code.lon) |=(e=code-entry e(nomm [%1 0])))
  =/  es=(list [b=bell e=code-entry])  ~(tap by code.lon0)
  =|  [keys=@ud q=@ud yes=@ud dif=@ud]
  |-  ^-  @
  ?~  es
    ~&  [%xs nam n -.c keys q yes dif]
    0
  =/  inl=nomm  -:(inlined b.i.es [code jets calls]:lon0 *jets-comp *comp-cache)
  =/  ns=(list nomm)  (weld (scag 60 (subs nomm.e.i.es)) (scag 60 (subs inl)))
  =.  keys  +(keys)
  |-  ^-  @
  ?~  ns  ^$(es t.es)
  =/  ds=(list need-ordered)  neds
  |-  ^-  @
  ?~  ds  ^$(ns t.ns)
  =/  a=?  (sound-far i.ns i.ds code.lon0 3)
  =/  b=(each ? tang)  (mule |.((sound-far i.ns i.ds cod1 3)))
  =/  same=?  &(?=(%& -.b) =(a p.b))
  $(ds t.ds, q +(q), yes ?:(a +(yes) yes), dif ?:(same dif +(dif)))
$(steps t.steps, n +(n))
'''


def gen(out, which, brk, cases_text=None):
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, 'lib.hoon'), 'w').write(SR.lib(False))
    open(os.path.join(out, 'ck.hoon'), 'w').write(
        RM.STEP + (cases_text if cases_text is not None else RM.cases(which)) +
        DRIVER.replace('BRKHERE', '&' if brk else '|'))


def num(x):
    return int(x.replace('.', ''))


def summ(paths):
    G = {}
    A = [0, 0, 0]
    S = {}
    crash = []
    O = [0, 0, 0]
    live = ''
    nc = 0
    for path in paths:
        ls = [l.rstrip('\n') for l in open(path, errors='replace')]
        ls = [l for l in ls if l.startswith('[%x') or l.startswith('exit')]
        k = [i for i, l in enumerate(ls) if l.startswith('[%xdone')]
        if not k:
            print('%s: UNFINISHED %s' % (path, ' '.join(l for l in ls if l.startswith('exit'))))
        else:
            ls = ls[:k[0]]
        for l in ls:
            f = l.strip('[]').split()
            if f[0] == '%xcase':
                nc += 1
            elif f[0] == '%xg':
                g = G.setdefault(f[4], [0] * 8)
                g[0] += 1
                for i, v in enumerate(f[5:12]):
                    g[i + 1] += num(v)
            elif f[0] == '%xa':
                A[0] += 1
                A[1] += num(f[4])
                A[2] += num(f[5])
            elif f[0] == '%xs':
                row = 'ska-poke (rows 9, 10)' if f[3] in ('%u', '%k', '%f') else 'other step'
                s = S.setdefault(row, [0] * 5)
                s[0] += 1
                for i, v in enumerate(f[4:8]):
                    s[i + 1] += num(v)
            elif f[0] == '%xo':
                for i, v in enumerate(f[3:6]):
                    O[i] += num(v)
            elif f[0] == '%xlive':
                live = l
            elif f[0] == '%xcrash':
                crash.append(l)
    print('cases: %d' % nc)
    print('gate record at every key of every state (cache: states, keys | csi agree closed sccs inl dec)')
    for v in sorted(G):
        g = G[v]
        print('  %-3s %5d %6d | %6d %6d %6d %6d %6d %6d' % tuple([v] + g))
    print('code table (ana): %d states, %d entries, %d with every direct callee and trap in the table' % tuple(A))
    print('+sound-far, old table against new (steps, old keys, queries, answered yes on the old table, differ)')
    for r in sorted(S):
        print('  %-22s %5d %6d %8d %8d %6d' % tuple([r] + S[r]))
    print('row 13, the two asserts of +need-ord-alloc-regs on the needs of nary.cache and mono.cache of every state and of nary of every cold compile: %d needs, %d with a [%%none ~] part under a cell, %d FAIL' % tuple(O))
    print('  the asserts on two needs that must fail and one that must pass: %s' % live)
    print('crashes: %d' % len(crash))
    for c in crash[:10]:
        print('  ' + c)


if __name__ == '__main__':
    if sys.argv[1] == '--sum':
        summ(sys.argv[2:])
        sys.exit(0)
    ct = None
    if '--cases' in sys.argv:
        ct = open(sys.argv[sys.argv.index('--cases') + 1]).read()
    gen(sys.argv[1], sys.argv[sys.argv.index('--set') + 1] if '--set' in sys.argv else None,
        '--break' in sys.argv, ct)
