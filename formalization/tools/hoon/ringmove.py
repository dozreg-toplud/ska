#!/usr/bin/env python3
"""ringmove.py (track X1, 2026-12-04; LEDGER 10.2 rows 8, 27, 28): the compiler's own straights
ACROSS a jets noun and ACROSS a poke, raw and after `+optimize`, EXECUTED on the real compiler.

  ringmove.py OUTDIR --set soft|live|flag|hint|pess|pess0|fast|staged|seq|stable [--break]
      writes OUTDIR/lib.hoon (softrun.py's copy of the library: the print `[%xpess (mug b)]` in
      `member` marks the bells whose final pass pessimizes) and OUTDIR/ck.hoon (the driver)
  RUNHOON_LIB=OUTDIR/lib.hoon runhoon.sh OUTDIR/ck.hoon 3000 > out.txt
  ringmove.py --sum out.txt [out2.txt ..]     the tallies

A case is a list of steps from the state the core is built with (`jets-hot = ~` throughout):
  [%u fol]      `+ska-poke` of `fol` on an unknown subject, then `+compiled-mono` of the root
  [%k sub fol]  the same on the subject `[sub x]` with `sub` known and `x` unknown
  [%j ~]        the poke `[%jets ~]` (`+ska-cole-settle`: pending registrations become rings)
  [%f sub fol]  the poke `[%full sub fol]`;  [%a reset list]  the poke `[%fast reset list]`
After every step, with `lon` the `long-ska` it leaves, the COLD compile of every key `b` of the
code table (`+compile-unary` of `b` and its SCC on an empty cache: the whole-subject straight
and the n-ary straight of `b`) is taken, and:

  [%xr case step kind mug mono? raw opt]     (rows 27, 28) for every key of the table BEFORE the
      step: its cold straight before against after.  `raw`: %eq (equal), %ring (equal after the
      ring ops %caf %csf %jmf %jsf are erased to %cal %csl %jmp %jsp: `RingSameN`), %diff.
      `opt`: the same of the two outputs of `+optimize` (`SameO`).  Row 27 is the lines of a
      pessimized bell at a step %u / %k (a `+ska-poke`), row 28 those at a step %j.
  [%xn case step kind changed before after]  the old keys whose ring the step changed, and the
      sizes of `call.cole`
  [%xv case step variant mug mono? raw opt uniform]   (rows 28, 8) the cold straight at `lon`
      against the cold straight at `lon` with ANOTHER `call.cole` (the only field of the jets
      noun a compile reads): %none (emptied; only where the real one has rings), %all (a ring
      of its own for every key), %half (for every other key), %shft (every real ring replaced
      by another).  Row 28 is `raw`/`opt` not %diff at the pessimized bells (where nothing
      pessimizes the row is proved); row 8 (`OptRing`) is: `raw` not %diff and `uniform` (both
      straights have one ring per callee) imply `opt` not %diff.

Sets.  soft, live, flag, hint, pess, pess0: the gates of softrun.py, one step %u each.  fast: six
SCCs that pessimize as %fast-registered cores (`~%` on the core, `~/` on each gate; the formula
builds the core, so the analysis registers it and the bells have rings: the `+coerce-soft` code
ends in %jsf).  staged: the same cores, first called on the KNOWN core noun (no registration, no
ring), then by the formula that builds the core (registration), then `[%jets ~]`, then an
unrelated gate, then another caller: rings arrive at bells that were compiled without.  seq: the
22 gates of pess and pess0 and the 13 of hint as ONE case of 35 steps (no variants).  stable: the
pokes of stable.hoon (37 %full, 4 %fast, 4 `[%jets ~]`: real rings on a three-arm core, memo
calls) as one case, the variants after every sixth step.

`--break` (LIVENESS): the other side of every comparison is compiled with a `jets-hot` that
holds every ring of its `call.cole` (the hypothesis `jets-hot = ~` of rows 27 and 28 dropped:
a ringed callee then has the need `[%this ~]`), so every key that calls a ringed bell must
give %diff.
"""
import os, re, sys

D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)
import softrun as SR

GAT = '(list [nam=@tas gat=*])'
SAMP = 's=[[a=* b=*] [c=* d=*]]'
B5 = '[-.a.s -.b.s -.d.s -.+.a.s -.+.b.s]'
R1 = '(p [[d.s +.a.s] [+.c.s b.s]])'
# the cores of `fast` and `staged`: name, jet label, arms
CORES = [
    ('r49', 'rt', [('p', '[[?:(.=(-.s +.s) (p [[c.s a.s] [b.s c.s]]) (p [[c.s a.s] +.s])) ?:(.=(0 (p [[c.s a.s] [b.s c.s]])) ?:(.=(a.s 0) +.s -.a.s) (p [+.s [a.s b.s]]))] (p [[a.s c.s] [a.s c.s]])]')]),
    ('r557', 'ru', [('p', '[?:(.=(a.s c.s) (p [[a.s d.s] [d.s a.s]]) -.a.s) ?:(.=(0 (q [[a.s b.s] [a.s c.s]])) ?:(.=(s 0) (p [[a.s b.s] [b.s d.s]]) (q [[d.s a.s] [d.s b.s]])) ?:(.=(0 (p [[a.s d.s] [a.s d.s]])) (q [[d.s c.s] [b.s c.s]]) (q [[d.s b.s] [c.s b.s]])))]'),
                    ('q', '[[(p [[c.s a.s] [d.s b.s]]) (p [[c.s d.s] [d.s a.s]])] [[(q [[b.s a.s] [a.s d.s]]) a.s] (p [[a.s d.s] [b.s a.s]])]]')]),
    ('k1', 'rv', [('p', '?@(c.s %s [-.a.s %s])' % (B5, R1))]),
    ('k9', 'rw', [('p', '?@(c.s %s ~_([%%leaf ~[-.a.s]] [-.a.s %s]))' % (B5, R1))]),
    ('k13', 'rx', [('p', '?@(c.s [-.a.s -.b.s -.d.s] [-.a.s %s])' % R1)]),
    ('k18', 'ry', [('p', '?@(c.s %s [-.a.s (q [[d.s +.a.s] [+.c.s b.s]])])' % B5),
                   ('q', '?@(c.s %s [-.b.s (p [[d.s +.a.s] [+.c.s b.s]])])' % B5)]),
]


def core_src(lab, arms, ind):
    t = ind + '=>  ~\n' + ind + '~%%  %%%s  ~  ~\n' % lab + ind + '|%\n'
    for a, body in arms:
        t += ind + '++  %s  ~/  %%%s  |=(%s %s)\n' % (a, a, SAMP, body)
    return t + ind + '--\n'


def cores():
    """`=/  cors=(list [nam=@tas cor=* fk=* fk2=* fc=*])`: the core noun, a call of `p` on the
    known core, another call of it, and the formula that builds the core and calls `p`."""
    t = '=/  cors=(list [nam=@tas cor=* fk=* fk2=* fc=*])\n  :~\n'
    for nam, lab, arms in CORES:
        t += '      =/  cor\n' + core_src(lab, arms, '        ')
        t += '      :*  %%%s\n          `*`cor\n' % nam
        t += '          =>([cor=cor s=*[[* *] [* *]]] !=((p:cor [[-<.s ->.s] [+<.s +>.s]])))\n'
        t += '          =>([cor=cor s=*[[* *] [* *]]] !=((p:cor [[->.s -<.s] [+<.s +<.s]])))\n'
        t += '          =>  *[[* *] [* *]]\n          !=\n          =/  s  .\n          =/  cor\n'
        t += core_src(lab, arms, '            ')
        t += '          (p:cor [[-<.s ->.s] [+<.s +>.s]])\n      ==\n'
    return t + '  ==\n'


def gates(name, which):
    return '=/  %s=%s\n  :~\n%s  ==\n' % (name, GAT, SR.SETS[which])


CASE = '(list [nam=@tas every=@ud steps=(list step)])'


def one_step(gs, which):
    fol = SR.FOLS.get(which, SR.FOL).replace('gat.i.cases', 'gat.i.gs')
    return '''=/  cases=%s
  =|  out=%s
  =/  gs  %s
  |-  ^+  out
  ?~  gs  (flop out)
  $(gs t.gs, out [[nam.i.gs 1 ^-((list step) ~[[%%u %s]])] out])
''' % (CASE, CASE, gs, fol)


def seq_steps(gs, which):
    fol = SR.FOLS.get(which, SR.FOL).replace('gat.i.cases', 'gat.i.gs')
    return '''  =/  gs  %s
  =.  out
    |-  ^+  out
    ?~  gs  out
    $(gs t.gs, out [[%%u %s] out])
''' % (gs, fol)


SWAP = "=>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))"


def cases(which):
    if which in ('soft', 'live', 'flag', 'hint', 'pess', 'pess0'):
        return gates('gates', which) + one_step('gates', which)
    if which == 'fast':
        return cores() + '''=/  cases=%s
  =|  out=%s
  |-  ^+  out
  ?~  cors  (flop out)
  $(cors t.cors, out [[nam.i.cors 1 ^-((list step) ~[[%%u fc.i.cors]])] out])
''' % (CASE, CASE)
    if which == 'staged':
        other = SR.FOL.replace('gat.i.cases', 'other')
        return cores() + '=/  other=*\n  %s\n' % SWAP + '''=/  cases=%s
  =|  out=%s
  |-  ^+  out
  ?~  cors  (flop out)
  =/  ss=(list step)
    :~  [%%k cor.i.cors fk.i.cors]
        [%%u fc.i.cors]
        [%%j ~]
        [%%u %s]
        [%%k cor.i.cors fk2.i.cors]
        [%%u fc.i.cors]
    ==
  $(cors t.cors, out [[nam.i.cors 1 ss] out])
''' % (CASE, CASE, other)
    if which == 'seq':
        return (gates('gp', 'pess') + gates('gq', 'pess0') + gates('gh', 'hint') +
                '=/  cases=%s\n  =|  out=(list step)\n' % CASE +
                seq_steps('gp', 'pess') + seq_steps('gq', 'pess0') + seq_steps('gh', 'hint') +
                '  ~[[%seq 1.000 (flop out)]]\n')
    if which == 'stable':
        # the 50 pokes of stable.hoon (its %dire pokes left out, its %e pokes as %full)
        t = open(os.path.join(D, 'stable.hoon')).read()
        t = t[t.index('=/  fk=*'):t.index('=/  erase')]
        return t + '''=/  cases=%s
  =|  out=(list step)
  |-  ^-  %s
  ?~  cmds  ~[[%%stable 6 (flop out)]]
  =/  c  i.cmds
  ?-  -.c
    %%f  $(cmds t.cmds, out [[%%f s.c f.c] out])
    %%e  $(cmds t.cmds, out [[%%f s.c f.c] out])
    %%a  $(cmds t.cmds, out [[%%a r.c p.c] out])
    %%j  $(cmds t.cmds, out [[%%j ~] out])
    %%d  $(cmds t.cmds)
  ==
''' % (CASE, CASE)
    raise Exception(which)


DRIVER = r'''
=/  brk=?  BRKHERE
=/  erase
  |=  n=*
  ^-  *
  ?@  n  n
  ?:  ?=([%jmf * * *] n)  [%jmp $(n +<.n) $(n +>-.n)]
  ?:  ?=([%jsf * * *] n)  [%jsp $(n +<.n) $(n +>-.n)]
  ?:  ?=([%caf * * * *] n)  [%cal $(n +<.n) $(n +>-.n) $(n +>+<.n)]
  ?:  ?=([%csf * * * *] n)  [%csl $(n +<.n) $(n +>-.n) $(n +>+<.n)]
  [$(n -.n) $(n +.n)]
=/  cmp
  |=  [a=* b=*]
  ^-  @tas
  ?:  =(a b)  %eq
  ?:  =((erase a) (erase b))  %ring
  %diff
::  one ring per callee (`RingUniform`)
=/  uni
  |=  s=straight
  ^-  ?
  =/  m=(jug bell (unit ring))
    %+  roll  ~(val by blocks.s)
    |=  [b=blob acc=(jug bell (unit ring))]
    =.  acc
      %+  roll  body.b
      |=  [p=pole acc=_acc]
      ?+  -.p  acc
        %cal  (~(put ju acc) a.p ~)
        %caf  (~(put ju acc) a.p `n.p)
        %csl  (~(put ju acc) a.p ~)
        %csf  (~(put ju acc) a.p `n.p)
      ==
    ?+  -.fin.b  acc
      %jmp  (~(put ju acc) a.fin.b ~)
      %jmf  (~(put ju acc) a.fin.b `n.fin.b)
      %jsp  (~(put ju acc) a.fin.b ~)
      %jsf  (~(put ju acc) a.fin.b `n.fin.b)
    ==
  (levy ~(val by m) |=(x=(set (unit ring)) =(1 ~(wyt in x))))
=/  fresh-all
  |=  [lon=long-ska hot=jets-comp]
  ^-  (map [bell ?] straight)
  =/  ks=(list bell)  ~(tap in ~(key by code.lon))
  =|  acc=(map [bell ?] straight)
  |-  ^-  (map [bell ?] straight)
  ?~  ks  acc
  =/  scc=(set bell)  -:(scc-of i.ks calls.lon ~)
  =/  r=[straight (map bell straight)]
    -:(compile-unary i.ks scc [code jets calls]:lon hot *comp-cache)
  =.  acc  (~(put by acc) [i.ks &] -.r)
  =.  acc  (~(put by acc) [i.ks |] (~(got by +.r) i.ks))
  $(ks t.ks)
=/  hot-of
  |=  cc=(map bell ring)
  ^-  jets-comp
  ?.  brk  ~
  =/  l=(list [b=bell r=ring])  ~(tap by cc)
  =|  acc=jets-comp
  |-  ^-  jets-comp
  ?~  l  acc
  $(l t.l, acc (~(put by acc) r.i.l [%this ~]))
=/  vars
  |=  lon=long-ska
  ^-  (list [tag=@tas cc=(map bell ring)])
  =/  real=(map bell ring)  call.cole.jets.lon
  =/  all=(map bell ring)
    =/  ks=(list bell)  ~(tap in ~(key by code.lon))
    =|  out=(map bell ring)
    =/  i=@ud  2
    |-  ^-  (map bell ring)
    ?~  ks  out
    $(ks t.ks, i +(i), out (~(put by out) i.ks [/zz i]))
  =/  half=(map bell ring)
    =/  ks=(list bell)  ~(tap in ~(key by code.lon))
    =|  out=(map bell ring)
    =/  i=@ud  2
    |-  ^-  (map bell ring)
    ?~  ks  out
    ?:  =(0 (mod i 2))  $(ks t.ks, i +(i))
    $(ks t.ks, i +(i), out (~(put by out) i.ks [/zh i]))
  =/  shft=(map bell ring)
    =/  l=(list [b=bell r=ring])  ~(tap by real)
    =|  out=(map bell ring)
    |-  ^-  (map bell ring)
    ?~  l  out
    $(l t.l, out (~(put by out) b.i.l [[%sh path.r.i.l] +(axe.r.i.l)]))
  ?:  =(~ real)  ~[[%all all] [%half half]]
  ~[[%none *(map bell ring)] [%all all] [%half half] [%shft shft]]
=/  st0  state
|-  ^-  @
?~  cases  ~&([%xdone ~] 0)
=.  state  st0
=/  nam=@tas  nam.i.cases
=/  every=@ud  every.i.cases
~&  [%xcase nam]
=/  steps=(list step)  steps.i.cases
=/  n=@ud  0
=|  fr0=(map [bell ?] straight)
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
=/  real=(map bell ring)  call.cole.jets.lon
=/  fr1=(map [bell ?] straight)  (fresh-all lon ~)
::  the old keys across the step
=/  frb=(map [bell ?] straight)  ?.(brk fr1 (fresh-all lon (hot-of real)))
=/  d0=@
  =/  l=(list [k=[bell ?] s=straight])  ~(tap by fr0)
  |-  ^-  @
  ?~  l  0
  =/  nw=straight  (~(got by frb) k.i.l)
  ~&  :*  %xr  nam  n  -.c  `@ux`(mug -.k.i.l)  +.k.i.l
          (cmp s.i.l nw)  (cmp (optimize s.i.l) (optimize nw))
      ==
  $(l t.l)
=/  chg=@ud
  =/  ks=(list bell)  ~(tap in ~(key by code.lon0))
  =|  a=@ud
  |-  ^-  @ud
  ?~  ks  a
  ?:  =((~(get by call.cole.jets.lon0) i.ks) (~(get by real) i.ks))  $(ks t.ks)
  $(ks t.ks, a +(a))
~&  [%xn nam n -.c chg ~(wyt by call.cole.jets.lon0) ~(wyt by real)]
::  the jets variants
=/  d1=@
  ?.  |(=(0 (mod +(n) every)) ?=(~ t.steps))  0
  =/  vs  (vars lon)
  |-  ^-  @
  ?~  vs  0
  =/  lv=long-ska  lon(call.cole.jets cc.i.vs)
  =/  fv=(map [bell ?] straight)  (fresh-all lv (hot-of cc.i.vs))
  =/  l=(list [k=[bell ?] s=straight])  ~(tap by fr1)
  |-  ^-  @
  ?~  l  ^$(vs t.vs)
  =/  ot=straight  (~(got by fv) k.i.l)
  ~&  :*  %xv  nam  n  tag.i.vs  `@ux`(mug -.k.i.l)  +.k.i.l
          (cmp s.i.l ot)  (cmp (optimize s.i.l) (optimize ot))
          &((uni s.i.l) (uni ot))
      ==
  $(l t.l)
$(steps t.steps, n +(n), fr0 fr1)
'''

STEP = '=/  step  $%([%u fol=*] [%k sub=* fol=*] [%j ~] [%f sub=* fol=*] [%a r=? p=(list [path sock])])\n'


def gen(out, which, brk):
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, 'lib.hoon'), 'w').write(SR.lib(False))
    open(os.path.join(out, 'ck.hoon'), 'w').write(
        STEP + cases(which) + DRIVER.replace('BRKHERE', '&' if brk else '|'))


def summ(paths, verbose=False):
    xr = {}
    xv = {}
    xn = {}
    bad = []
    ncase = 0
    for path in paths:
        ls = [l.rstrip('\n') for l in open(path, errors='replace')]
        ls = [l for l in ls if l.startswith('[%x') or l.startswith('exit')]
        ex = [l for l in ls if l.startswith('exit')]
        k = [i for i, l in enumerate(ls) if l.startswith('[%xdone')]
        if not k:
            print('%s: UNFINISHED %s' % (path, ' '.join(ex)))
        else:
            # the harness evaluates twice: the first evaluation
            ls = ls[:k[0]]
        ls = [l for l in ls if not l.startswith('exit')]
        cur = None
        pess = {}
        rows = []
        for l in ls:
            f = l.strip('[]').split()
            if f[0] == '%xcase':
                cur = f[1]
                ncase += 1
            elif f[0] == '%xpess':
                pess.setdefault(cur, set()).add(f[1])
            else:
                rows.append((cur, f))
        for cur, f in rows:
            if f[0] == '%xr':
                _, nam, n, kind, mug, mono, raw, opt = f
                p = 'pess' if mug in pess.get(cur, ()) else 'other'
                row = 27 if kind in ('%u', '%k', '%f') else 28
                key = ('step %s (row %d)' % (kind, row), p, raw, opt)
                xr[key] = xr.get(key, 0) + 1
                if raw == '%diff' or opt == '%diff':
                    bad.append(l_of(f))
            elif f[0] == '%xv':
                _, nam, n, tag, mug, mono, raw, opt, un = f
                p = 'pess' if mug in pess.get(cur, ()) else 'other'
                key = (tag, p, raw, opt, un)
                xv[key] = xv.get(key, 0) + 1
                if raw == '%diff' or opt == '%diff' or un != '%.y':
                    bad.append(l_of(f))
            elif f[0] == '%xn':
                _, nam, n, kind, chg, a, b = f
                if chg != '0':
                    xn[kind] = xn.get(kind, 0) + int(chg.replace('.', ''))
    print('cases: %d' % ncase)
    print('across a step (cold straight of an old key before / after): step, bell, raw, optimized: pairs')
    for k in sorted(xr):
        print('  %-18s %-5s %-6s %-6s %6d' % (k + (xr[k],)))
    print('old keys whose ring a step changed: %s' % (xn or 'none'))
    print('across a jets noun (cold straight at the real call.cole / at a variant): variant, bell, raw, optimized, uniform: pairs')
    for k in sorted(xv):
        print('  %-6s %-5s %-6s %-6s %-4s %6d' % (k + (xv[k],)))
    r8 = sum(v for k, v in xv.items() if k[2] == '%ring' and k[4] == '%.y')
    r8b = sum(v for k, v in xv.items() if k[2] == '%ring' and k[4] == '%.y' and k[3] == '%diff')
    print('row 8 instances (raw pair equal up to rings and not equal, both uniform): %d, of them optimized %%diff: %d' % (r8, r8b))
    print('lines with a %%diff or a non-uniform straight: %d' % len(bad))
    if verbose:
        for b in bad:
            print('  ' + b)


def l_of(f):
    return '[' + ' '.join(f) + ']'


if __name__ == '__main__':
    if sys.argv[1] == '--sum':
        v = '-v' in sys.argv
        summ([a for a in sys.argv[2:] if a != '-v'], v)
        sys.exit(0)
    gen(sys.argv[1], sys.argv[sys.argv.index('--set') + 1], '--break' in sys.argv)
