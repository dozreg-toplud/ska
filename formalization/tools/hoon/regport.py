#!/usr/bin/env python3
"""regport.py (track X6, 2026-12-04): THE PORT of a fixed driver to the registered corpus.

  regport.py DRIVER.hoon OUTDIR [--keep] [--set NAMES] [--lib BASE.hoon] [--spec NAME]
  regport.py --plain OUTDIR [--set NAMES] [--lib BASE.hoon] [--clear]
  regport.py --records OUT.txt     (the prints of a run, one per line)
  then (from formalization/tools/hoon):
  heavy.sh 4G env RUNHOON_LIB=OUTDIR/lib.hoon runhoonreg.sh OUTDIR/test.hoon SECS > OUTDIR/out.txt

The registered corpus (track X3, regcorpus.py) is the boot poke of hoon.hoon (`hoon-fol` on the
sock `[& 0]`: the analysis registers hoon.hoon's layers), then gates poked THROUGH THEIR ARM: the
formula of an expression over `s`, compiled against `[s=TYPE ..ride]`, on the sock
`[[| &] [0 ..ride]]` (the sample unknown, the core known).  A fixed driver pokes `[%full s f]`
(the sock `[& s]`) or calls `+ska-poke` on a sock of its own (`[| 0]`, `[| ~]`, `&+s`), so it
cannot name that sock.  The port does two things and touches no driver file:

1. OUTDIR/lib.hoon is the library (or BASE.hoon, an instrumented library of another script) with
   ONE test added at the head of `+ska-poke`: a formula `[11 [%x6reg 1 bus] f]` is poked as `f`
   on the sock `bus`.  Every other formula is poked as before (the test is `?=`, nothing else).
   So `+poke %full`, and every driver that calls `+ska-poke` itself, poke the registered sock.
2. OUTDIR/test.hoon is a prelude (the cases of regcorpus.py as such TAGGED formulas, the boot
   first, faces `x6hc`, `x6bus`, `x6reg`, `x6tagged`) followed by the driver, whose case list is
   REPLACED by the registered cases in the driver's own format (`?:  &  REG  OLD`: the old list
   stays in the text as the dead branch), or, with --keep, prefixed by them.  A driver that
   rebuilds the formula or the sock itself gets a textual patch listed in DRIVERS (`patch`).

--set: `small` (default: dec add sub mul lent flop weld turn sum arms1 arms2), `made` (ucore u1 u2
u3 u3b u3c u4 u5 u6), `regsmall` (both), `all` (regcorpus.py's DEFAULT), or names a,b,..  The boot
is always first.  --plain writes a driver of its own: the cases poked by `+poke %full` (the real
poke: +ska-poke, +scc-of, +compiled-mono, +optimize) with a print `[%case nam]` before each, for
the Python drivers that instrument the library (pessfinal.py through sccloop.py's library);
--clear empties nary, mono, sure, inl before each case (as sccfall.py's driver does).
"""
import os
import re
import sys

D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)
from regcorpus import CASES, DEFAULT, SOFT, MEAN, ORDER, CALL, MUTUAL, MUTSOFT, ZERO, FINISH, SWEEP, LATER, NEVER, HOT, UNREACH, COLD  # noqa: E402  (read only)

SETS = {
    'small': ['dec', 'add', 'sub', 'mul', 'lent', 'flop', 'weld', 'turn', 'sum', 'arms1', 'arms2'],
    'made': ['ucore', 'u1', 'u2', 'u3', 'u3b', 'u3c', 'u4', 'u5', 'u6'],
}
SETS['regsmall'] = SETS['small'] + SETS['made']
SETS['all'] = DEFAULT
SETS['soft'] = SOFT  # track X9: K43's fourteen cases of the soft class (regcorpus.py)
SETS['mean'] = MEAN  # track X9: K44's six cases of %mean with a computed trap
SETS['order'] = ORDER  # track X10: two soft entries that allocate in +soft-emit (y4, z3)
SETS['call'] = CALL  # track X11: the three forms of %2 at a non-empty soft map (K47, K48, K49)
SETS['mutual'] = MUTUAL  # track X11: a core of two members calling each other, member by member
SETS['mutsoft'] = MUTSOFT  # track X12: a SOFT call between members of a multi-bell SCC
SETS['zero'] = ZERO  # track X12: the zero cells of softaudit.py, at a non-empty soft map
SETS['finish'] = FINISH  # track X12: three allocating soft entries; an allocating %mean beside a %call
SETS['sweep'] = SWEEP  # track X13: the zero cells of sweepaudit.py (+run-shape at a non-empty sofs.gen)
SETS['later'] = LATER  # track X13: a sweep that changes what a later sweep finds (sure.cache, keep)
SETS['never'] = NEVER  # track X14: the cells no record met (%11 other atom, %mean computed trap sound, %6 kerf big)
SETS['hot'] = HOT  # track X14: a hot jet callee (run with sccreal.py --hot)
SETS['unreach'] = UNREACH  # track X14: calls whose callee the pill never compiles, the callee not trivial
SETS['cold'] = COLD  # track X15: the inputs of coldsure.py's histories (one loop at three knowledges, zz poked directly)
SETS['mean5'] = [n for n in MEAN if n != 'm6']  # track X11: `mean` without m6 (its keys are the closure of mug) for the table guards

#  driver -> the face of its case list, the item made from `nam`, `sub`, `fol` (the tagged
#  formula), and textual patches (old, new), each of which must occur exactly once
DRIVERS = {
    'hintcalls.hoon': dict(list='cmds', item='[nam [%full sub fol]]'),
    'onecall.hoon': dict(list='cmds', item='[nam [%full sub fol]]'),
    'direoff.hoon': dict(list='cmds', item='[%f sub fol]'),
    'hotempty.hoon': dict(list='cmds', item='[%f sub fol]'),
    'stable.hoon': dict(list='cmds', item='[%f sub fol]'),
    'plantcache.hoon': dict(list='cmds', item='[sub fol]'),
    'unaryenv.hoon': dict(list='cmds', item='[sub fol]'),
    #  the driver returns to the fresh state every `keep` cases (1): all cases on one state,
    #  the %dire pokes after the last
    'ordalloc.hoon': dict(list='cases', item='[sub fol]', patch=[
        ('=/  keep=@ud  1\n', '=/  keep=@ud  (lent x6tagged)\n')]),
    #  the driver returns to the fresh state every `keep` cases (1): all cases on one state,
    #  the %dire pokes after the last
    'answers.hoon': dict(list='cases', item='[sub fol]', patch=[
        ('=/  keep=@ud  1\n', '=/  keep=@ud  (lent x6tagged)\n')]),
    'meancalls.hoon': dict(list='cmds', item='[%full sub fol]'),
    #  ringmove.py's driver (ck.hoon of `ringmove.py OUT --set ..`, --spec ringmove): ONE case
    #  whose steps are the registered cases as `[%u fol]` (+ska-poke on `[| ~]`, the tag's sock)
    'ringmove': dict(list='cases', whole='~[[%reg 1 (turn x6tagged |=([nam=@tas sub=* fol=^] ^-(step [%u fol])))]]'),
    'topopt.hoon': dict(list='cmds', item='[nam [%full sub fol]]'),
    'topfin.hoon': dict(list='cmds', item='[nam [%full sub fol]]'),
    'memodump.hoon': dict(list='cases', item='[nam fol]'),
    #  track I24: every case poked by `+poke %full` on one state, the rows after each
    'hitone.hoon': dict(list='cmds', item='[nam sub fol]'),
    #  the driver slams a constant gate on an unknown sample; the tagged formula is the case
    'sccwrites.hoon': dict(list='cases', item='[nam fol]', patch=[
        ('=/  fol=*  [8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]', '=/  fol=*  gat.i.cases')]),
    #  the driver reruns the analysis half of +ska-poke on `[[& s] fol]`: there the sock and the
    #  formula of the tag
    'jettedmodel.hoon': dict(list='cmds', item='[%f sub fol]', patch=[
        ('  =/  fol=^  ;;(^ f.c)\n  =/  root-identity=identity  [[& s.c] fol]',
         '  =/  fol=^  (x6fol ;;(^ f.c))\n  =/  root-identity=identity  [(x6sock [& s.c] ;;(^ f.c)) fol]'),
        #  its walk `infos` reads `[%3 p]`, `[%4 p]` at `+<`, and the fields after the body of
        #  `[%11 p q body]` and `[%mean p b q body k]` as nomms (`;;(bell x)` then crashes on
        #  ream's code): the walk of the nomm type, as `dcalls` of hintcalls.hoon
        ('    %3     $(n +<.n)\n    %4     $(n +<.n)\n', '    %3     $(n +.n)\n    %4     $(n +.n)\n'),
        ('    %11    ?@  +<.n  $(n +>.n)\n           (weld $(n +<+.n) $(n +>.n))\n',
         '    %11    ?@  +<.n  $(n +>-.n)\n           (weld $(n +<+.n) $(n +>-.n))\n'),
        ('    %mean  (weld $(n +<.n) $(n +>.n))\n', '    %mean  (weld $(n +<.n) $(n +>+<.n))\n')]),
}

LIB_ANCHOR = ('++  ska-poke\n'
              '  |=  [[bus=sock fol=^] lon=long-ska hot=(set ring)]\n'
              '  ^-  [[bell (list [pax=path tem=sock clue=*])] long-ska]\n')
LIB_PATCH = ('  ::  regport.py (track X6): a tagged formula [11 [%x6reg 1 bus] f] is f on bus\n'
             '  =?  bus  ?=([%11 [%x6reg %1 *] ^] fol)  ;;(sock +<+>.fol)\n'
             '  =?  fol  ?=([%11 [%x6reg %1 *] ^] fol)  ;;(^ +>.fol)\n')


def names_of(arg):
    if arg in SETS:
        return SETS[arg]
    ns = arg.split(',')
    for n in ns:
        assert n in CASES, 'no case %s in regcorpus.py' % n
    return ns


def prelude(names):
    out = ['::  regport.py (track X6, 2026-12-04): the registered corpus as tagged formulas',
           '~&  [%x6same =(ride .*(0 hoon-fol))]',
           '=/  x6hc  ..ride',
           '=/  x6bus=sock  [[| &] [0 x6hc]]',
           '=/  x6reg=(list [nam=@tas bus=sock fol=*])',
           '  :~  [%boot [& 0] hoon-fol]']
    for n in names:
        typ, exp = CASES[n]
        out.append('      :+  %%%s  x6bus\n      =>  [s=*%s x6hc]\n      !=\n      %s' % (n, typ, exp))
    out += ['  ==',
            '=/  x6tagged=(list [nam=@tas sub=* fol=^])',
            '  %+  turn  x6reg',
            '  |=  [nam=@tas bus=sock fol=*]',
            '  [nam ?@(bus 0 data.bus) [11 [%x6reg 1 bus] fol]]',
            '::  the formula and the sock a tagged formula stands for',
            '=/  x6fol  |=(f=^ ^-(^ ?.(?=([%11 [%x6reg %1 *] ^] f) f ;;(^ +>.f))))',
            '=/  x6sock  |=([b=sock f=^] ^-(sock ?.(?=([%11 [%x6reg %1 *] ^] f) b ;;(sock +<+>.f))))',
            '']
    return '\n'.join(out)


def write_lib(out, base):
    lib = open(base or os.path.join(D, '..', '..', '..', 'desk', 'lib', 'nock-compilation.hoon')).read()
    assert lib.count(LIB_ANCHOR) == 1, 'the head of +ska-poke is not found once'
    lib = lib.replace(LIB_ANCHOR, LIB_ANCHOR + LIB_PATCH)
    open(os.path.join(out, 'lib.hoon'), 'w').write(lib)


def port(drv, out, names, keep, base, spec_name=None):
    spec = DRIVERS[spec_name or os.path.basename(drv)]
    txt = open(drv).read()
    for old, new in spec.get('patch', []):
        assert txt.count(old) == 1, 'patch not found once in %s: %r' % (drv, old[:60])
        txt = txt.replace(old, new)
    m = list(re.finditer(r'^=/  %s=(.*)\n' % spec['list'], txt, re.M))
    assert len(m) == 1, 'the case list %s is not found once' % spec['list']
    m = m[0]
    typ = m.group(1)
    reg = spec.get('whole') or '(turn x6tagged |=([nam=@tas sub=* fol=^] %s))' % spec['item']
    if keep:
        head = '=/  %s=%s\n  %%+  weld  %s\n  ^-  %s\n' % (spec['list'], typ, reg, typ)
    else:
        head = '=/  %s=%s\n  ?:  &  %s\n' % (spec['list'], typ, reg)
    txt = txt[:m.start()] + head + txt[m.end():]
    open(os.path.join(out, 'test.hoon'), 'w').write(prelude(names) + txt)
    write_lib(out, base)


PLAIN = r'''=/  cases  x6tagged
|-  ^-  @
?~  cases
  ~&  [%x6fin %keys ~(wyt by code.long-ska.state) %cole ~(wyt by call.cole.jets.long-ska.state)]
  0
~&  ^-(* [%case nam.i.cases])
%CLEAR%=^  p  ..poke  (poke [%full sub.i.cases fol.i.cases])
$(cases t.cases)
'''
CLEAR = '''=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
'''


def records(path):
    """The prints of a run, one per line (a pretty-printed noun joined), the run's two
    evaluations cut to the first when they are equal."""
    ls, cur, dep = [], None, 0
    for l in open(path).read().split('\n'):
        if cur is None:
            if not l.startswith('['):
                continue
            cur = ''
        cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep <= 0:
            ls.append(' '.join(cur.split())); cur, dep = None, 0
    h = len(ls) // 2
    if h and len(ls) % 2 == 0 and ls[:h] == ls[h:]:
        ls = ls[:h]
    return ls


def main(a):
    if a[0] == '--records':
        print('\n'.join(records(a[1])))
        return
    def opt(k, d=None):
        return a[a.index(k) + 1] if k in a else d
    names = names_of(opt('--set', 'small'))
    base = opt('--lib')
    if a[0] == '--plain':
        out = a[1]
        os.makedirs(out, exist_ok=True)
        open(os.path.join(out, 'test.hoon'), 'w').write(
            prelude(names) + PLAIN.replace('%CLEAR%', CLEAR if '--clear' in a else ''))
        write_lib(out, base)
        return
    drv, out = a[0], a[1]
    os.makedirs(out, exist_ok=True)
    port(drv, out, names, '--keep' in a, base, opt('--spec'))


if __name__ == '__main__':
    main(sys.argv[1:])
