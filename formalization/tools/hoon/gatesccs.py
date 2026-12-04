#!/usr/bin/env python3
"""gatesccs.py (track N7, 2026-12-04; LEDGER 10 row 7): does the gate `+compile-unary` keep
`sccs.cache`, as the field `rest` of the gate record says (`GateRest8.rest` / `GateRestH.rest`,
`lemmas/Glue/UnaryGate8.lean`: `RK (sccsNoun st.cache.sccs) ..` of the cache after the gate's
`+compile-scc-in`), and has the key an `sccs.cache` entry when the gate is entered?

  gatesccs.py IN.hoon OUT.hoon        an instrumented copy of the library IN.hoon (question (a))
  gatesccs.py --driver OUT.hoon       the driver of question (b), for the PLAIN library
  gatesccs.py --sum NAME=out.txt ..   the tally of (a) (the committed one is in gatesccs.txt)

(a) Two prints in `+compile-unary`, at every call the pokes make:
  [%n7a (mug func) has keys lack]   at the entry: `sccs.cache` has an entry at the key `func`;
                                    the keys of `code.long-ska`; how many of them have NO
                                    `sccs.cache` entry
  [%n7b (mug func) same]            at the exit: `sccs.cache` of the cache returned is the one
                                    the gate got
  on the corpora of gatetab.py (`sccreal.py OUT --hint`, `sccreal.py OUT`, `calleecomp.py OUT`:
  `gatesccs.py OUT/lib.hoon OUT/lib-gs.hoon`, `RUNHOON_LIB=OUT/lib-gs.hoon runhoon.sh OUT/ck.hoon`)
  and on the registered corpus (`regcorpus.py --driver ck.hoon`, the plain library through this
  script, `runhoonreg.sh`), every run through heavy.sh.

(b) The driver: the nine `%full` pokes of plantcache.hoon on one state, then at EVERY key `b` of
the code table `+compile-unary b scc ..` (`scc` the SCC of `b`) under `+mule` from four caches:
  %own     the state's cache after `+scc-of b` (the gate as the pokes run it: a `UnaryRun` state)
  %reach   the state's own cache, with no `+scc-of` first (a reached state, any key)
  %nosccs  the state's cache with `sccs`, `nary` and `sure` emptied (`mono`, `inl` kept)
  %empty   the empty cache
The last two are caches `PGood6` allows (`lemmas/Compiler/PokeLinkGood*.lean`): its clauses on
`sccs.cache` are `SccsGoodM`, `SccsIs`, `SccsClosedM` (each universal over the ENTRIES, so true of
the empty map) and `NaryClosedM` (every `nary` key has an `sccs` entry: `nary` is emptied, and
`sure` with it, `sureKeys`); `mono` and `inl` are asked keys of the table (`monoKeys`, `inlKeys`)
and the class of the straights, which the state's own have.  No clause says that a key of the
code table has an `sccs.cache` entry.  Prints:
  [%n7p tag runs returned crashed has changed]   per cache: gates run, returned, crashed; keys with
                                    an `sccs.cache` entry at the entry; gates that returned a
                                    cache with ANOTHER `sccs.cache`
  [%n7c tag (mug b) before after key]            one per changed gate: the sizes of `sccs.cache`
                                    before and after, and whether the key has an entry after
and first THE WITNESSES, each on a FRESH state: after the poke number `n` alone, the state with
the EMPTY cache (the state of `%full` between `+ska-poke` and `+scc-of`, the model's `midSt`), the
gate at the root bell `func` and its SCC:
  [%n7w n keys before after same key-after hot0 func-is-key (mug func)]
  (`keys` of the code table; the sizes of `sccs.cache` before and after the gate; `same`: the
  map is unchanged; the root has an entry after; `jets-hot` is `~`; the root is a key)
"""
import re
import sys
from collections import Counter

GATE_ANCHOR = '''  ^-  [[straight (map bell straight)] cache=comp-cache]
  =/  args  +<
  %-  road-pure  |.
'''
GATE_PRINT = '''  ^-  [[straight (map bell straight)] cache=comp-cache]
  =/  args  +<
  ~&  :*  %n7a
          (mug func)
          (~(has by sccs.cache) func)
          ~(wyt by code.long-ska)
          (lent (skip ~(tap in ~(key by code.long-ska)) ~(has by sccs.cache)))
      ==
  =;  n7-res=[[straight (map bell straight)] cache=comp-cache]
    ~&  [%n7b (mug func) =(sccs.cache sccs.cache.n7-res)]
    n7-res
  %-  road-pure  |.
'''

DRIVER = r'''::  gatesccs.py --driver (track N7, 2026-12-04): see the header of the script.
=/  fc=*
  !=
  =>  ~
  =<  b
  ~%  %c  ~  ~
  |%
  ++  a  42
  ++  b  [a 3]
  --
=/  fg=*
  !=
  =>  ~
  =<  (f 3 4)
  |%
  ++  f  |=([a=@ b=@] [b a])
  --
=/  dec=*  [8 [1 0] 8 [1 6 [5 [0 30] 4 0 6] [0 6] 9 2 10 [6 4 0 6] 0 1] 9 2 0 1]
=/  even=*  [6 [5 [1 0] 0 6] [1 0] 6 [5 [1 1] 0 6] [1 1] 9 2 10 [6 8 [9 2 10 [6 0 14] 0 7] 9 2 0 1] 0 1]
=/  cmds=(list [s=* f=*])
  :~  [0 fc]
      [0 fg]
      [7 dec]
      [[even [5 0]] [9 2 0 1]]
      [0 [11 [%bout 1 0] fg]]
      [0 [11 %bout fc]]
      [9 [11 [%bout 1 0] dec]]
      [[even [7 0]] [11 [%bout 1 0] [9 2 0 1]]]
      [[even [5 0]] [7 [0 1] [9 2 0 1]]]
  ==
::  the witnesses: for each poke alone, a fresh state, the empty cache, the gate at the root
::
=/  wit=@
  =/  n=@ud  0
  =/  cs  cmds
  |-  ^-  @
  ?~  cs  0
  =/  cor  ..poke
  =^  p  cor  (poke:cor [%full s.i.cs ;;(^ f.i.cs)])
  =/  st  state.cor
  =/  func=bell  ;;(bell +<.p)
  =/  ls  [code jets calls]:long-ska.st
  =/  scc=(set bell)  -:(scc-of func calls.long-ska.st sccs.cache.st)
  =/  ca=comp-cache  *comp-cache
  =/  r  (compile-unary func scc ls jets-hot.st ca)
  ~&  :*  %n7w
          n
          ~(wyt by code.long-ska.st)
          ~(wyt by sccs.ca)
          ~(wyt by sccs.cache.r)
          =(sccs.ca sccs.cache.r)
          (~(has by sccs.cache.r) func)
          =(~ jets-hot.st)
          (~(has by code.long-ska.st) func)
          (mug func)
      ==
  $(cs t.cs, n +(n))
=/  plant
  |=  st=_state
  ^-  @
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.st)
  =/  ls  [code jets calls]:long-ska.st
  =/  tally
    |=  [tag=@tas b=bell scc=(set bell) ca=comp-cache acc=(list @ud)]
    ^-  (list @ud)
    =/  acc=(list @ud)  ?~(acc ~[0 0 0 0 0] acc)
    =/  ru  (mule |.((compile-unary b scc ls jets-hot.st ca)))
    =/  ok=?  ?=(%& -.ru)
    =/  chg=?  ?.(?=(%& -.ru) | !=(sccs.ca sccs.cache.p.ru))
    ~?  chg
      ?>  ?=(%& -.ru)
      [%n7c tag (mug b) ~(wyt by sccs.ca) ~(wyt by sccs.cache.p.ru) (~(has by sccs.cache.p.ru) b)]
    :~  +((snag 0 acc))
        ?:(ok +((snag 1 acc)) (snag 1 acc))
        ?:(ok (snag 2 acc) +((snag 2 acc)))
        ?:((~(has by sccs.ca) b) +((snag 3 acc)) (snag 3 acc))
        ?:(chg +((snag 4 acc)) (snag 4 acc))
    ==
  =|  [own=(list @ud) rea=(list @ud) nos=(list @ud) emp=(list @ud)]
  |-
  ?~  ent
    ~&  [%n7p %own own]
    ~&  [%n7p %reach rea]
    ~&  [%n7p %nosccs nos]
    ~&  [%n7p %empty emp]
    0
  =/  b=bell  b.i.ent
  =/  qw  (scc-of b calls.long-ska.st sccs.cache.st)
  =/  scc=(set bell)  -.qw
  =.  own  (tally %own b scc cache.st(sccs +.qw) own)
  =.  rea  (tally %reach b scc cache.st rea)
  =.  nos  (tally %nosccs b scc cache.st(sccs ~, nary ~, sure ~) nos)
  =.  emp  (tally %empty b scc *comp-cache emp)
  $(ent t.ent)
|-
?~  cmds
  ~&  [%keys ~(wyt by code.long-ska.state) %hot0 =(~ jets-hot.state) %sccs ~(wyt by sccs.cache.state)]
  (add wit (plant state))
=^  p  ..poke  (poke [%full s.i.cmds ;;(^ f.i.cmds)])
$(cmds t.cmds)
'''


def num(x):
    return int(x.replace('.', ''))


def flag(x):
    assert x in ('%.y', '%.n'), x
    return x == '%.y'


def read(path):
    """The gates of the FIRST evaluation (`runhoon.sh` evaluates the driver twice)."""
    ent, ext = [], []
    lines = open(path).read().split('\n')
    exits = [l.strip() for l in lines if l.startswith('exit ')]
    for line in lines:
        m = re.match(r'\s*\[%n7a (\S+) (\S+) (\S+) (\S+)\]\s*$', line)
        if m:
            ent.append((num(m.group(1)), flag(m.group(2)), num(m.group(3)), num(m.group(4))))
            continue
        m = re.match(r'\s*\[%n7b (\S+) (\S+)\]\s*$', line)
        if m:
            ext.append((num(m.group(1)), flag(m.group(2))))
        elif '%n7' in line:
            raise SystemExit('unread line: ' + line)
    assert len(ent) % 2 == 0 and ent[:len(ent) // 2] == ent[len(ent) // 2:], 'the two evaluations differ'
    ent = ent[:len(ent) // 2]
    return ent, ext, exits


if sys.argv[1] == '--driver':
    open(sys.argv[2], 'w').write(DRIVER)
    sys.exit(0)

if sys.argv[1] == '--sum':
    print('gatesccs.py --sum, 2026-12-04 (track N7), question (a): at every call of `+compile-unary` by a')
    print('poke, has the key an `sccs.cache` entry, and is `sccs.cache` after the gate the one before it?')
    print('(first evaluation of the driver; exits: gates that returned, counted over both evaluations)')
    print()
    print('%-22s %6s %10s %12s %22s %8s %10s' % ('corpus', 'gates', 'key has', 'key has no', 'code keys with no', 'exits', 'sccs kept'))
    print('%-22s %6s %10s %12s %22s %8s %10s' % ('', '', 'an entry', 'entry', 'entry (max per gate)', '', ''))
    tot = Counter()
    for arg in sys.argv[2:]:
        name, path = arg.split('=', 1)
        ent, ext, exits = read(path)
        has = sum(1 for e in ent if e[1])
        lack = max([e[3] for e in ent] or [0])
        same = sum(1 for e in ext if e[1])
        print('%-22s %6d %10d %12d %22d %8d %10d   (%s)' % (name, len(ent), has, len(ent) - has, lack, len(ext), same,
                                                            ', '.join(exits)))
        tot['gates'] += len(ent); tot['has'] += has; tot['ext'] += len(ext); tot['same'] += same
        tot['lack'] = max(tot['lack'], lack)
    print('%-22s %6d %10d %12d %22d %8d %10d' % ('all', tot['gates'], tot['has'], tot['gates'] - tot['has'], tot['lack'],
                                                 tot['ext'], tot['same']))
    sys.exit(0)

src = open(sys.argv[1]).read()
assert src.count(GATE_ANCHOR) == 1, src.count(GATE_ANCHOR)
open(sys.argv[2], 'w').write(src.replace(GATE_ANCHOR, GATE_PRINT))
