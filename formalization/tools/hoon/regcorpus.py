#!/usr/bin/env python3
"""regcorpus.py (track X3, 2026-12-04, TEST ONLY): a corpus in which the cores ARE registered as a
boot registers them, and the counts of calls to RINGED bells (bells with an entry of
`call.cole.jets.long-ska`) at every compile kind.  `jets-hot` is `~` throughout (the formalized
scope): a ring changes the op (`%jmf` `%jsf` `%caf` `%csf`), never the callee's need.

  regcorpus.py --driver OUT.hoon [--cases a,b,..] [--small]
      the driver.  Run it with runhoonreg.sh (NOT runhoon.sh: it reads `hoon-fol`, the formula
      hoon.hoon compiles to).  Case `boot` pokes `hoon-fol` on the known subject `0`
      (`+ska-poke`, `+scc-of`, `+compiled-mono`: what `[%full 0 hoon-fol]` does before
      `+optimize`): the analysis walks the `~%` hints of the six layers and registers them
      (`/k135` .. `/pen/qua/tri/two/one/k135`).  Every other case pokes the formula of an
      expression over `s`, compiled against `[s=TYPE ..ride]`, on the sock `[[| &] [0 ..ride]]`
      (the sample unknown, the core of hoon.hoon known), on ONE state, caches kept: the formula
      evaluates the ARM of the gate (`[9 ax 0 3]`), so the analysis runs the `~/` hint of every
      gate it reaches, registers the gate's core under its registered parent, and
      `+ska-cole-update` of the same poke gives the gate's `$` its ring.  (The `real` corpus of
      sweepleaf.py / pessreal.hoon pokes `[8 [1 gate] ..]` with the gate a constant on a fresh
      state: no parent is registered, every child registration misses, `call.cole` stays `~`.)
      Default cases, small first: dec add sub mul lent flop weld turn sum arms1 arms2 ucore u1
      u2 u3 u3b u3c u4 u5 u6 jam cue mink scot ream (`--small`: without ream).  `ucore`, `u1`..`u6` are
      cores of the test registered under `/pen/..` (`~%  %xa  +  ~` over `..ride`), written
      to be the smallest inputs of their kind (see the comments at `CASES`).
  regcorpus.py IN.hoon OUT.hoon
      an instrumented copy of a library (prints of raw nouns; bells as mugs; a loobean `0` is
      yes).  It can be applied on top of sweepleaf.py, sofpush.py, softcall.py, sccsclosed.py
      (no anchor of theirs is cut), not on top of inlcoh.py (which copies `+inlined`).
  regcorpus.py --sum NAME=out.txt ..       the table (committed: regcorpus.txt); `out.txt:+u` takes
                                           only the cases whose name starts with `u`, `:-u` the others
  regcorpus.py --k26 out.txt               the conjuncts of `SoftCallOk` that softcall.py prints,
                                           at EVERY soft call of an n-ary compile (needs the
                                           prints of softcall.py and of this script in one run)
  regcorpus.py --show out.txt CASE         every record of one case
  regcorpus.py --softrun-cases small|pess|hoon|reg CASES.txt [PRE.hoon]
      cases for softrun.py (the CONTRACT of n-ary and whole-subject code executed against
      `+mink`) with registered cores: `small` eight gates whose body builds a `~%` core (a root
      registration; the gates of softring.hoon, a registered door, hinted loops, a two-member
      SCC): `softrun.py OUT --cases CASES.txt`, runhoon.sh; `pess` the six pessimizing cores of
      ringmove.py's `fast`: `softrun.py OUT --set pess --cases CASES.txt`; `hoon` gates of
      hoon.hoon through their arms after the boot poke: `softrun.py OUT --cases CASES.txt --pre
      PRE.hoon`, runhoonreg.sh; `reg` (track S2) as `hoon` with every case of DEFAULT (the corpus of
      rawinvdump.py), for `softrun.py OUT --cases CASES.txt --pre PRE.hoon --hint`: its hinted members
  regcorpus.py --gatefields-cases CASES.txt [a,b,..]
      one case for `gatefields.py OUT --cases CASES.txt` (runhoonreg.sh): the boot poke, then
      the cases dec .. u6 as steps (track X4: or the cases named)

The compile kinds:
  unary    the whole-subject run of `+compile-unary` (`mono` `&`)
  one      the `%done` compile by `member` of a bell alone in its SCC that does not call itself
           (no sweep: `done` of `+compile-scc-in`); its nomm is `+inlined`'s
  final    the `%done` compile by `member` of a member of an SCC that went through the sweeps
  sweep    the `%may` / `%must` compiles (`+run-shape`)
  inlined  the walk of `+inlined` on a miss of `inl.cache`: the direct calls it looks at, and
           those it replaces by the callee's nomm (a one-bell callee with no self call)

The prints:
  [%x3u S b ring calls]            `+compile-unary` before its run: the bell has a ring; the
                                   direct calls and `%mean`s of the table nomm, each
                                   `[c mean key in-scc ring]` (`key`: 0 none, 1 atom, 2 cell)
  [%x3m S b mode one ring rin calls]
                                   `member` after `+inlined`: mode, one-bell, the bell has a
                                   ring, the ring (`(unit [path axe])`); the calls of the nomm
                                   `+inlined` returned
  [%x3c mono S b c key sof ring hot in-scc tail rin]
                                   `+run`, a direct call that is compiled (after the push of
                                   `sof`): `tail` the goal is `%done`, `rin` the callee's ring
  [%x3p mono S b c key ring]       `+run`, a direct call DROPPED (pure callee, product unused)
  [%x3n mono S b c konst ring in-scc]
                                   `+run`, a `%mean` that reaches `+callee-need` or pushes a
                                   constant (at `mono` `&` only the constant ones get here)
  [%x3s S b c key sof ring in-scc] `+run-shape`, a direct call that is not dropped
  [%x3q S b c key ring]            `+run-shape`, a direct call dropped
  [%x3t S b c konst ring in-scc]   `+run-shape`, a `%mean`
  [%x3i b c key safe ring]         `+inlined` (a miss), a direct call
  [%x3j b c ring]                  `+inlined` replaces that call by the callee's nomm
The driver: `[%case nam]` before a case (as sweepleaf.py's drivers), `[%x3reg nam new code cole
root-ring pend]` after its `+ska-poke`, `[%x3end nam nary nary-ringed mono hot]` after its
compile, `[%x3fin code cole nary nary-ringed rung]` at the end (`rung`: the bells a `[%jets ~]`
poke would still give a ring, `+ska-cole-settle`).
"""
import re
import sys
from collections import Counter, OrderedDict, defaultdict

# ---------------------------------------------------------------- the library prints
WALK = r'''++  x3-calls
  |=  [n=nomm scc=(set bell) cole=(map bell ring)]
  ^-  *
  =/  cs=(list [c=bell mean=? key=@])
    |-  ^-  (list [c=bell mean=? key=@])
    ?-    n
        [^ *]    (weld $(n -.n) $(n +.n))
        [%0 *]   ~
        [%1 *]   ~
        [%2 *]
      =/  r  (weld $(n p.n) $(n q.n))
      ?~  info.n  r
      [[b.u.info.n | ?~(k.u.info.n 0 ?@(u.k.u.info.n 1 2))] r]
    ::
        [%3 *]   $(n p.n)
        [%4 *]   $(n p.n)
        [%5 *]   (weld $(n p.n) $(n q.n))
        [%6 *]   :(weld $(n p.n) $(n q.n) $(n r.n))
        [%7 *]   (weld $(n p.n) $(n q.n))
        [%10 *]  (weld $(n q.p.n) $(n q.n))
        [%11 *]
      ?@  p.n  $(n q.n)
      (weld $(n q.p.n) $(n q.n))
    ::
        [%12 *]  (weld $(n p.n) $(n q.n))
        [%mean *]
      [[b.n & ?~(k.n 0 1)] (weld $(n p.n) $(n q.n))]
    ==
  %+  turn  cs
  |=  [c=bell mean=? key=@]
  [(mug c) mean key (~(has in scc) c) (~(has by cole) c)]
::
'''
A_WALK = '++  inlined\n  ~%  %inlined  ..ride  ~\n'

A_UNARY = '''  =^  nex=next  gen
    (~(run comp gen) & nomm:(~(got by code.long-ska) func) [%done ~] ~ ~)
'''
P_UNARY = '''  ~&  ^-  *
      :*  %x3u  (mug scc)  (mug func)
          (~(has by call.cole.jets.long-ska) func)
          (x3-calls nomm:(~(got by code.long-ska) func) scc call.cole.jets.long-ska)
      ==
'''
A_MEM = '    =^  =nomm  cache  (inlined b long-ska jets-hot cache)\n'
P_MEM = '''    ~&  ^-  *
        :*  %x3m  (mug scc)  (mug b)  mode
            &(?=([* ~ ~] scc) !(~(has in (~(gut by calls.long-ska) b ~)) b))
            (~(has by call.cole.jets.long-ska) b)
            (~(get by call.cole.jets.long-ska) b)
            (x3-calls nomm scc call.cole.jets.long-ska)
        ==
'''
A_CALL = '      =^  call-blocks=$@(@uwoo [opt=@uwoo pes=[sub=@uvre o=@uwoo]])  gen\n'
P_CALL = '''      ~&  ^-  *
          :*  %x3c  mono  (mug scc)  (mug b)  (mug b-callee)
              ?~(key 0 ?@(u.key 1 2))
              sof
              ?=(^ rin)
              ?=(^ (biff rin ~(get by jets-hot)))
              (~(has in scc) b-callee)
              ?=(%done -.goal)
              rin
          ==
'''
A_DROP = '''      ?:  &(callee-pure ?=(%next -.goal) (none-equivalent laz.goal))
        ::  The product is not used and the function is pure: drop
        ::
'''
P_DROP = '''        ~&  ^-  *
            :*  %x3p  mono  (mug scc)  (mug b)  (mug b-callee)
                ?~(key 0 ?@(u.key 1 2))
                (~(has by call.cole.jets.long-ska) b-callee)
            ==
'''
A_MEAN = '''      =^  b-ned=need-ordered  gen
        ?^  konst  [[%none ~] gen]
        (callee-need b.nomm)
'''
P_MEAN = '''      ~&  ^-  *
          :*  %x3n  mono  (mug scc)  (mug b)  (mug b.nomm)
              ?=(^ konst)
              (~(has by call.cole.jets.long-ska) b.nomm)
              (~(has in scc) b.nomm)
          ==
'''
A_SCALL = '''        ?.  ?&  ?=(~ k.u.info.nomm)
                !(sound (made p.nomm sup) ned)
                ?|  (need-soft ned sur less.b-callee)
                    (hinted p.nomm code.long-ska)
                    (hinted q.nomm code.long-ska)
                ==
            ==
'''
P_SCALL = '''        ~&  ^-  *
            :*  %x3s  (mug scc)  (mug b)  (mug b-callee)
                ?~(k.u.info.nomm 0 ?@(u.k.u.info.nomm 1 2))
                ?&  ?=(~ k.u.info.nomm)
                    !(sound (made p.nomm sup) ned)
                    ?|  (need-soft ned sur less.b-callee)
                        (hinted p.nomm code.long-ska)
                        (hinted q.nomm code.long-ska)
                    ==
                ==
                (~(has by call.cole.jets.long-ska) b-callee)
                (~(has in scc) b-callee)
            ==
'''
A_SDROP = '''      =^  l-sub  gen
        ?:  drop  $(nomm p.nomm, goal [%next none])
'''
P_SDROP = '''      ~?  drop
        ^-  *
        :*  %x3q  (mug scc)  (mug b)  (mug b-callee)
            ?~(k.u.info.nomm 0 ?@(u.k.u.info.nomm 1 2))
            (~(has by call.cole.jets.long-ska) b-callee)
        ==
'''
A_SMEAN = '''      =^  ned=need-ordered  gen
        ?^  (mean-konst b.nomm k.nomm)  [[%none ~] gen]
        (callee-need b.nomm)
'''
P_SMEAN = '''      ~&  ^-  *
          :*  %x3t  (mug scc)  (mug b)  (mug b.nomm)
              ?=(^ (mean-konst b.nomm k.nomm))
              (~(has by call.cole.jets.long-ska) b.nomm)
              (~(has in scc) b.nomm)
          ==
'''
A_INL = '    =/  c=bell  b.u.info.nomm\n'
P_INL = '''    ~&  ^-  *
        :*  %x3i  (mug b)  (mug c)
            ?~(k.u.info.nomm 0 ?@(u.k.u.info.nomm 1 2))
            (safe-fol-fol q.nomm)
            (~(has by call.cole.jets.long-ska) c)
        ==
'''
A_INLJ = '    [[%7 p m] cache]\n'
P_INLJ = '''    ~&  ^-(* [%x3j (mug b) (mug c) (~(has by call.cole.jets.long-ska) c)])
'''
#  (anchor, print, where): 'b' before the anchor, 'a' after it
PATCHES = [(A_WALK, WALK, 'b'), (A_UNARY, P_UNARY, 'b'), (A_MEM, P_MEM, 'a'), (A_CALL, P_CALL, 'b'),
           (A_DROP, P_DROP, 'a'), (A_MEAN, P_MEAN, 'b'), (A_SCALL, P_SCALL, 'b'),
           (A_SDROP, P_SDROP, 'b'), (A_SMEAN, P_SMEAN, 'b'), (A_INL, P_INL, 'a'), (A_INLJ, P_INLJ, 'b')]

# ---------------------------------------------------------------- the driver
#  name -> (type of the sample, the expression): compiled against `[s=TYPE ..ride]`
CASES = OrderedDict([
    ('dec', ('@', '(dec s)')),
    ('add', ('[@ @]', '(add s)')),
    ('sub', ('[@ @]', '(sub s)')),
    ('mul', ('[@ @]', '(mul s)')),
    ('lent', ('(list)', '(lent s)')),
    ('flop', ('(list)', '(flop s)')),
    ('weld', ('[(list) (list)]', '(weld s)')),
    ('turn', ('(list @)', '(turn s |=(a=@ +(a)))')),
    ('sum', ('(list @)', '(roll s add)')),
    ('arms1', ('[a=(list) b=@ c=@]', '(mul (lent a.s) (add b.s c.s))')),
    ('arms2', ('[a=(list @) b=(list @)]', '(weld (flop a.s) (turn b.s |=(x=@ (add x 1))))')),
    # a core of the test registered under hoon.hoon's last layer, whose arms call jetted gates
    ('ucore', ('(list @)', '''=/  cor
        =>  +
        ~%  %xa  +  ~
        |%
        ++  f  ~/  %f  |=(l=(list @) ?~(l 0 (add i.l (f t.l))))
        ++  g  ~/  %g  |=(l=(list @) (mul 2 (f l)))
        --
      (g:cor s)''')),
    # u1: an unregistered gate calls a `~/` gate that does not loop (one-bell callee with a ring)
    ('u1', ('@', '''=/  cor
        =>  +
        ~%  %xb  +  ~
        |%
        ++  h  ~/  %h  |=(a=@ +(a))
        --
      =/  w  |=(a=@ [(h:cor a) (h:cor +(a))])
      (w s)''')),
    # u2: an unregistered loop calls a `~/` loop outside its SCC (sweep and final pass)
    ('u2', ('(list @)', '''=/  cor
        =>  +
        ~%  %xc  +  ~
        |%
        ++  k  ~/  %k  |=(a=@ ?:(.=(a 0) 0 (k (dec a))))
        --
      |-  ^-  @
      ?~  s  0
      (add (k:cor i.s) $(s t.s))''')),
    # u3, u3b, u3c: the gates of softring.hoon under hoon.hoon's last layer: a `~/` gate with a
    # SOFT tail call of itself, one with the soft call in a cons, and an unregistered loop that
    # calls itself softly and a `~/` loop directly
    ('u3', ('[i=@ j=* k=*]', '''=/  cor
        =>  +
        ~%  %xd  +  ~
        |%
        ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))
        --
      (g:cor s)''')),
    ('u3b', ('[i=@ j=* k=*]', '''=/  cor
        =>  +
        ~%  %xf  +  ~
        |%
        ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))
        --
      (g:cor s)''')),
    ('u3c', ('[i=@ j=* k=*]', '''=/  cor
        =>  +
        ~%  %xg  +  ~
        |%
        ++  g  ~/  %g  |=(n=@ ?:(.=(n 0) 0 [n $(n 0)]))
        --
      =/  h  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [(g:cor i.s) -.-.j.s] $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      (h s)''')),
    # u4: a `~_` trap that calls a `~/` gate (a `%mean` whose trap bell is unregistered, with a
    #     ringed callee inside), and a `~/` gate under a hint
    ('u4', ('@', '''=/  cor
        =>  +
        ~%  %xe  +  ~
        |%
        ++  t  ~/  %t  |=(a=@ ^-(tank [%leaf (reap a 'x')]))
        ++  u  ~/  %u  |=(a=@ ~_((t a) ?:(.=(a 3) !! (dec a))))
        --
      (u:cor s)''')),
    # u5: a registered DOOR: the arm `ent` (alone in its SCC, a ring) tail-calls the arm `lop`
    #     (a loop, a ring) on its whole subject: the call shape `[%2 [%0 1] [%1 f] ..]` of the
    #     soft class, at a one-bell compile, with a ringed callee
    ('u5', ('[i=@ j=* k=*]', '''=/  cor
        =>  +
        ~%  %xi  +>  ~
        |_  s=[i=@ j=* k=*]
        ++  ent  lop
        ++  lop  ?:(.=(i.s 9) -.-.j.s lop(i.s .+(i.s), j.s 5, k.s -.j.s))
        --
      ~(ent cor s)''')),
    # u6: a `%mean` whose TRAP is a registered core (`~>  %mean.tr`, the trap reads the sample)
    ('u6', ('@', '''=/  tr
        ~%  %xj  +>  ~
        |.  ^-  tank  [%leaf ~[s]]
      ~>  %mean.tr
      ?:(.=(s 3) !! (dec s))''')),
    ('jam', ('*', '(jam s)')),
    ('cue', ('@', '(cue s)')),
    ('mink', ('[[* *] $-(^ (unit (unit)))]', '(mink s)')),
    ('scot', ('@ud', "(scot %ud s)")),
    ('ream', ('@t', '(ream s)')),
    # not in the default list
    # u7 (track X4): the smallest one-bell compile with a SOFT tail call AND another direct call
    #     (`dec`, a ring, `sof` `|`): outside both disjuncts of `OneStat` (regone.py, reason B1)
    ('u7', ('[i=@ j=* k=*]', '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    # u8 (track X4): one soft call that is NOT a tail call (in a cons), no other direct call
    ('u8', ('[i=@ j=* k=*]', '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      [7 (lop s)]''')),
    # u9 (track X8): an SCC of TWO members whose calls to each other are soft (the loop of u3 split
    #     into two arms): both `%done` compiles outside `MemDoneStat` (cov.py, cov.txt section 3)
    ('u9', ('[i=@ j=* k=*]', '''=/  cor
        |%
        ++  ev  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s (od [.+(i.s) 5 -.j.s])))
        ++  od  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s (ev [.+(i.s) 5 -.j.s])))
        --
      (ev:cor s)''')),
    ('div', ('[@ @]', '(div s)')),
    ('mod', ('[@ @]', '(mod s)')),
    ('end', ('[[@ @] @]', '(end s)')),
    ('mook', ('tone', '(mook s)')),
    ('ride', ('[type @]', '(ride s)')),
])

# The set `soft` (track X9, 2026-12-05; the fourteen cases of track K43's scratch `regx.py`, made
# cases here, and X9's y1 .. y5 below): soft calls of the loop of u7 (`dec` ringed beside it) at the three cases of the soft
# class that no committed registered guard held.  v1 .. v6: a `%6` under a `%next` goal with the
# soft call beneath it (v2, v4, v5, v6 variants); w1 .. w5: a dropped cell-tag hint (`%foo`, not
# `hint-dynamic`) whose clue is not `safe-nomm`; x1 .. x3: a `%mean` with a constant trap.  Not in
# DEFAULT: `regport.py --set soft`, `sccreal.py OUT --hint --one --reg soft`.
_T = '[i=@ j=* k=*]'
SOFT_CASES = [
    # the `%6` in the head of a cons
    ('v1', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)) k.s]
      (lop [(dec i.s) j.s k.s])''')),
    # the `%6` under a `%4`, a ringed call in the other branch
    ('v2', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  @
        .+  ?:(.=(i.s 9) (dec i.s) $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop s)''')),
    # the `%6` beneath kept `%spot` hints (u7 under `!:`)
    ('v3', (_T, '''!:
      =/  lop
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    # a `%6` in a branch of the `%6`, in a part
    ('v4', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [?:(.=(i.s 9) ?:(.=(i.s 3) -.j.s k.s) $(i.s .+(i.s), j.s 5, k.s -.j.s)) (dec i.s)]
      (lop s)''')),
    # the `%6` pinned, its product read by parts (a need with parts at the `%6`)
    ('v5', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) j.s $(i.s .+(i.s), j.s [k.s 5], k.s -.j.s))
        [-.x +.x (dec i.s)]
      (lop s)''')),
    # the same with the test a `%6` too and both branches calls
    ('v6', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(?|(.=(i.s 9) .=(i.s 11)) [(dec i.s) k.s] $(i.s .+(i.s), j.s [k.s 5], k.s -.j.s))
        [-.x i.s]
      (lop s)''')),
    # the hint over the `%6` with the soft tail call, the clue reads the subject
    ('w1', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ~>  %foo.[i.s k.s]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    # the clue is a ringed call
    ('w2', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ~>  %foo.[(dec i.s) j.s]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    # the hint in a part, the soft call beneath it (under `%next`)
    ('w3', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [~>(%foo.[j.s i.s] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))) k.s]
      (lop [(dec i.s) j.s k.s])''')),
    # the hint in the caller of the loop (a one-bell compile with no self call)
    ('w4', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      ~>  %foo.[i.s (dec i.s)]
      (lop [(dec i.s) j.s k.s])''')),
    # the hint in the soft branch itself: the soft tail call is the formula of the hint
    ('w5', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:  .=(i.s 9)  -.-.j.s
        ~>  %foo.[i.s j.s]
        $(i.s .+(i.s), j.s 5, k.s -.j.s)
      (lop [(dec i.s) j.s k.s])''')),
    # a `%mean` with a constant trap (`~_  leaf+..`), the soft call beneath it
    ('x1', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ~_  leaf+"boom"
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    # the same in a part (under `%next`)
    ('x2', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [~_(leaf+"boom" ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))) k.s]
      (lop [(dec i.s) j.s k.s])''')),
    # the `%mean` in the soft branch: the soft tail call is its formula
    ('x3', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:  .=(i.s 9)  -.-.j.s
        ~_  leaf+"boom"
        $(i.s .+(i.s), j.s 5, k.s -.j.s)
      (lop [(dec i.s) j.s k.s])''')),
    # y1 .. y5 (track X9): the soft call beneath a `%6` under `%next` whose product a later fork
    # reads by parts (a lazy need), so that the `%6` takes the other branches of `+run`
    # (`sixbranch.py`): y1 the fork, y2 `+kerf` (both branches whole), y3 `+kerf` (`+this-only`),
    # y5 `+leap` (both branches pass `k.s` as the head); y4 (`+kerf` by `+soft-fork`) is below
    ('y1', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
        ?:(.=(k.s 0) -.x +.x)
      (lop [(dec i.s) j.s k.s])''')),
    ('y2', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) .?(-.-.j.s) $(i.s .+(i.s), j.s 5, k.s -.j.s))
        ?:(.=(k.s 0) -.x +.x)
      (lop [(dec i.s) j.s k.s])''')),
    ('y3', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
        ?:(.=(k.s 0) x 0)
      (lop [(dec i.s) j.s k.s])''')),
    ('y5', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) [k.s -.-.j.s] [k.s $(i.s .+(i.s), j.s 5, k.s -.j.s)])
        ?:(.=(i.s 0) -.x +.x)
      (lop [(dec i.s) j.s k.s])''')),
]
# The set `order` (track X10, 2026-12-05): `y4` (track X9: `+kerf` by `+soft-fork`, the second soft
# call takes the product of the `%6` apart) and `z3` (the same loop called as `(lop s)`).  At their
# loop's `%done` compile TWO soft entries (two calls of one callee) allocate registers and labels in
# `+soft-emit`, so the order of `+soft-done` (`~(tap by soft.gen)`) shows in the blocks.  Track X9's
# `finOkG` walked `FM` in the list's order and gave 5 there (its FINDING 2); it runs over the
# treaps since (`TreapMap.tap`, the order of the pill and of the proved link `finGateS2`).
ORDER_CASES = [
    ('y4', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
        ?:(.=(k.s 0) x $(i.s .+(i.s), j.s x))
      (lop [(dec i.s) j.s k.s])''')),
    ('z3', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
        ?:(.=(k.s 0) x $(i.s .+(i.s), j.s x))
      (lop s)''')),
]
# The set `mean` (track X9, 2026-12-05): track K44's six cases of `%mean` with a computed trap
# (scratch `regy.py` `y1` .. `y6`, here `m1` .. `m6`).  `m6` (the trap reads the whole subject
# through `mug`) holds the compile where the check's per-callee `sof` gave one soft entry too many
# (`envR` of SccLoopHintRegCheck.lean is per call since).  Its sweep is 500 compiles of the closure of
# `mug` (34 MB of data): the dump keeps the cases only (`sccreal.py --hint-dump .. --keep-cases`).
MEAN_CASES = [
    ('m1', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ~_  ~>(%slog.[0 leaf+"hi"] leaf+"boom")
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    ('m2', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ~_  [%leaf ~[`@tD`i.s]]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
    ('m3', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [~_(~>(%slog.[0 leaf+"hi"] leaf+"boom") ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))) k.s]
      (lop [(dec i.s) j.s k.s])''')),
    ('m4', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [~_([%leaf ~[`@tD`i.s]] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))) k.s]
      (lop [(dec i.s) j.s k.s])''')),
    ('m5', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:  .=(i.s 9)  -.-.j.s
        ~_  [%leaf ~[`@tD`i.s]]
        $(i.s .+(i.s), j.s 5, k.s -.j.s)
      (lop [(dec i.s) j.s k.s])''')),
    ('m6', (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ~_  ~>(%slog.[0 leaf+"hi"] [%leaf ~[`@tD`(mug s)]])
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      (lop [(dec i.s) j.s k.s])''')),
]
# The set `call` (track X11, 2026-12-05): the inputs that tracks K47, K48, K49 built in scratch for
# the three forms of `%2` at a NON-EMPTY soft map (the memo-keyed call, the indirect call, a direct
# call whose `p` is not `[%0 1]`), all in or beside the soft loop of u7.  Renamed (their scratch
# names clash): K47's `regz.py` z1..z5, z8, z9 are p1..p5, p8, p9; K48's `regk.py` y1, y2, y6, y4b,
# y5b, y3, y3b, y3c, y10, y11 are q1, q2, q6, q4b, q5b, q3, q3b, q3c, q10, q11; K49's `regk.py` w1, w3
# are t1, t3.  p2 is the regression test of the model's repair (K47's FINDING: the keyed call ran
# the plain `+kerf`, repaired by K48).  `sccreal.py OUT --hint --one --reg call`; guards in
# `checks/Ska/SccLoopHintCallCheck.lean`.
def _lop(body):
    return (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        %s
      (lop [(dec i.s) j.s k.s])''' % body)
_LOP = '''=/  lop
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
      '''
CALL_CASES = [
    # K47 z1: a memo key (`~+`) in the test
    ('p1', _lop('?:(.=(~+(.+(i.s)) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
    # K47 z2: a memo key in an argument of the soft call (K47's FINDING, the model's repair)
    ('p2', _lop('?:(.=(i.s 9) -.-.j.s $(i.s ~+(.+(i.s)), j.s 5, k.s -.j.s))')),
    # K47 z3: an indirect call (`.*` of a computed formula) in the test
    ('p3', _lop('?:(.=(.*(i.s k.s) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
    # K47 z4: an indirect call in an argument of the soft call
    ('p4', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .*(i.s k.s), j.s 5, k.s -.j.s))')),
    # K47 z5: the tail call written as a raw `%2` with a constant formula on a computed subject
    ('p5', _lop('?:(.=(i.s 9) -.-.j.s .*(..$(i.s .+(i.s), j.s 5, k.s -.j.s) [9 2 0 1]))')),
    # K47 z8: the loop called by a raw `%2` (constant formula, computed subject) in the test
    ('p8', _lop('?:(.=(.*(..$(i.s 9, j.s 5, k.s -.j.s) [9 2 0 1]) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
    # K47 z9: the same in an argument of the soft call (soft itself, at a non-empty soft map)
    ('p9', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .*(..$(i.s 9, j.s 5, k.s 0) [9 2 0 1]), j.s 5, k.s -.j.s))')),
    # K48 y1: a memo key under a `%6` in a part of the soft call's subject formula
    ('q1', _lop('?:(.=(i.s 9) -.-.j.s $(i.s ?:(.=(i.s 3) ~+(.+(i.s)) 7), j.s 5, k.s -.j.s))')),
    # K48 y2: a memo key beneath TWO soft entries
    ('q2', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s $(i.s ~+(.+(i.s)), j.s 5, k.s -.j.s)))')),
    # K48 y6: a memo key in an argument of a soft call that is NOT a tail call (in a cons)
    ('q6', _lop('?:(.=(i.s 9) -.-.j.s [7 $(i.s ~+(.+(i.s)), j.s 5, k.s -.j.s)])')),
    # K48 y4b: the key's product taken apart under the soft need
    ('q4b', _lop('?:(.=(i.s 9) -.-.j.s $(i.s -:~+([i.s k.s]), j.s 5, k.s -.j.s))')),
    # K48 y5b: two keys, in the test and in a branch of a `%6` in an argument
    ('q5b', _lop('?:(.=(i.s 9) -.-.j.s $(i.s ?:(.=(~+(.+(i.s)) 3) ~+(.+(.+(i.s))) 7), j.s 5, k.s -.j.s))')),
    # K48 y3, y3b, y3c: a key as the last call under `%done` (the other branch of a `%6`); the
    # loop is then not soft: an EMPTY soft map
    ('q3', _lop('?:(.=(i.s 9) -.-.j.s ?:(.=(i.s 8) ~+(-.-.k.s) $(i.s .+(i.s), j.s 5, k.s -.j.s)))')),
    ('q3b', _lop('?:(.=(i.s 9) -.-.j.s ?:(.=(i.s 8) ~+(.+(i.s)) $(i.s .+(i.s), j.s 5, k.s -.j.s)))')),
    ('q3c', _lop('?:(.=(i.s 9) -.-.j.s ?:(.=(i.s 8) ~+(.+(i.s)) [7 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))')),
    # K48 y10, y11: a direct call with `p` not `[%0 1]` that is NOT soft, at a non-empty soft map
    ('q10', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .*(..$(i.s 9, j.s [[1 2] 3], k.s 0) [9 2 0 1]), j.s 5, k.s -.j.s))')),
    ('q11', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .*(..$(i.s .+(i.s), j.s [[1 2] 3], k.s 0) [9 2 0 1]), j.s 5, k.s -.j.s))')),
    # K49 w1, w3: a memo key as the LAST call under `%done` at a NON-EMPTY soft map (the soft call
    # is of another callee, `lop`, in the branch `+run` compiles first)
    ('t1', (_T, _LOP + '''=/  out
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 8) ~+(.+(i.s)) (lop [i.s 5 k.s]))
      (out [(dec i.s) j.s k.s])''')),
    ('t3', (_T, _LOP + '''=/  out
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 8) ~+(.+(i.s)) [7 (lop [i.s 5 k.s])])
      (out [(dec i.s) j.s k.s])''')),
    # track X11 aim 2, the cases nobody had executed, in the soft loop: (a) a scry (`%12`) in an
    # argument of the soft call (s1: k.s whole, the call is then not soft; s3: i.s; s4: in a cons)
    # and in the test (s2)
    ('s1', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s .^(* k.s)))')),
    ('s2', _lop('?:(.=(.^(@ k.s) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
    ('s3', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .^(@ i.s), j.s 5, k.s -.j.s))')),
    ('s4', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s [.^(* k.s) -.j.s]))')),
    # (b) a `%11` with an atom tag that `+run` keeps (`hint-static`: %bout, %xray, line 4303): in the
    # test, in an argument, around the soft call
    ('h1', _lop('?:(.=(~>(%bout i.s) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
    ('h2', _lop('?:(.=(i.s 9) -.-.j.s $(i.s ~>(%xray .+(i.s)), j.s 5, k.s -.j.s))')),
    ('h3', _lop('?:(.=(i.s 9) -.-.j.s ~>(%bout $(i.s .+(i.s), j.s 5, k.s -.j.s)))')),
    # (d) an edit at axis 0 written as raw Nock: +fol-loop (line 2671) makes it `[%0 0]`
    ('e1', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s .*(k.s [10 [0 [1 5]] [0 1]])))')),
    # (e) a memo-keyed call of a PURE callee whose product is not used, which `+run` DROPS (line 3966,
    # before the key is read; the callee is never compiled): X11's d3 (the smallest, no loop), d1 (in
    # an argument of the soft call), and track K50's scratch `regk50.py` v5, v6 (here dr5, dr6: `=/  x
    # ~+([7 8])`, at an empty and at a non-empty soft map).  The guards failed there until `envR` read
    # `cod` from the code table (X11, the check's environment only).
    ('d3', (_T, '=+(~+(7) i.s)')),
    ('d1', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s =+(~+(7) -.j.s)))')),
    ('dr5', (_T, '''=/  out
        |=  s=[i=@ j=* k=*]
        =/  x  ~+([7 8])
        k.s
      (out [(dec i.s) j.s k.s])''')),
    ('dr6', (_T, _LOP + '''=/  out
        |=  s=[i=@ j=* k=*]
        =/  x  ~+([7 8])
        (lop [i.s 5 k.s])
      (out [(dec i.s) j.s k.s])''')),
    # (a) track K50's scratch `regk50.py` s1..s4 (here sc1..sc4): `.^` in the test of the soft loop, in
    # an argument of the soft call, as the last node under `%done` beside a soft call of another
    # callee, in a cons whose tail holds a soft call compiled first
    ('sc1', _lop('?:(.=(.^(@ %x /a) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
    ('sc2', _lop('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s .^(* %x /a), k.s -.j.s))')),
    ('sc3', (_T, _LOP + '''=/  out
        |=  s=[i=@ j=* k=*]
        ?:(.=(i.s 8) .^(* %x /a) (lop [i.s 5 k.s]))
      (out [(dec i.s) j.s k.s])''')),
    ('sc4', (_T, _LOP + '''=/  out
        |=  s=[i=@ j=* k=*]
        [.^(* %x /a) (lop [i.s 5 k.s])]
      (out [(dec i.s) j.s k.s])''')),
    # (f) a memo key that is a CELL: `~+` gives an atom (its clue is a constant atom); `~>  %memo.[1 2]`
    # writes a constant cell clue, which +fol-loop (line 2713) makes `memo-key`; +run then calls with
    # the whole subject (line 3985, `this`) by `%csm`.  In an argument of the soft call; in the test
    ('f1', _lop('?:(.=(i.s 9) -.-.j.s $(i.s ~>(%memo.[1 2] .+(i.s)), j.s 5, k.s -.j.s))')),
    ('f2', _lop('?:(.=(~>(%memo.[1 2] .+(i.s)) 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))')),
]
# The set `mutual` (track X11 aim 4, 2026-12-05): a core of two members that call each other (the
# multi-bell SCC of `hitscc.hoon`), its context `+` (the sample and hoon.hoon, not the case's
# battery) so that both cases share the bells; each member poked as the case's root (mu1 `ev`, mu2
# `od`), and the sweep pokes every member again.  mu3, mu4: the same with a cell argument that one
# member takes apart and the other passes an atom for (a soft call between the members).
_MU = """=/  c
        =>  +
        |%
        ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
        ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
        --
      """
_MS = """=/  c
        =>  +
        |%
        ++  ev  |=(t=[i=@ j=*] ^-(* ?:(=(0 i.t) -.-.j.t (od (dec i.t) 5))))
        ++  od  |=(t=[i=@ j=*] ^-(* ?:(=(0 i.t) -.j.t (ev (dec i.t) j.t))))
        --
      """
MUTUAL_CASES = [
    ('mu1', ('[i=@ j=*]', _MU + '(ev:c i.s)')),
    ('mu2', ('[i=@ j=*]', _MU + '(od:c i.s)')),
    ('mu3', ('[i=@ j=*]', _MS + '(ev:c s)')),
    ('mu4', ('[i=@ j=*]', _MS + '(od:c s)')),
]
# The set `mutsoft` (track X12 aim 1, 2026-12-05): a SOFT call BETWEEN members of a multi-bell SCC
# (mu3, mu4 made none: there each member reads its argument's part on one path only, so the final
# shapes take it whole).  Here the callee reads a part on EVERY path and the caller passes an atom
# (or a part of its own subject) for it: `sof` holds at the member callee in the `%done` pass
# (`+callee-need` reads `map-local`, the sweeps' shape; `+callee-sure` the sweeps' `sure.cache`).
# mx1, mx2: od -> ev in a tail position, poked through ev / od; mx3: the same call in a cons (not a
# tail call, `%call`); mx4: three members ev -> od -> th -> ev; mx5, mx6: ev -> od, od's need of `j`
# split by passing it on, with and without a kept hint in od's argument.
def _mx(*arms):
    return ('=/  c\n        =>  +\n        |%\n' +
            ''.join('        ++  %s  |=(t=[i=@ j=*] ^-(* %s))\n' % a for a in arms) + '        --\n      ')
_EV = ('ev', '?:(=(0 i.t) -.-.j.t (od (dec i.t) -.j.t))')
_EV5 = ('ev', '?:(=(0 i.t) -.-.j.t (od (dec i.t) [-.j.t 0]))')
MUTSOFT_CASES = [
    ('mx1', ('[i=@ j=*]', _mx(_EV, ('od', '?:(=(0 i.t) j.t (ev (dec i.t) 5))')) + '(ev:c s)')),
    ('mx2', ('[i=@ j=*]', _mx(_EV, ('od', '?:(=(0 i.t) j.t (ev (dec i.t) 5))')) + '(od:c s)')),
    ('mx3', ('[i=@ j=*]', _mx(_EV, ('od', '?:(=(0 i.t) j.t [7 (ev (dec i.t) 5)])')) + '(ev:c s)')),
    ('mx4', ('[i=@ j=*]', _mx(_EV, ('od', '?:(=(0 i.t) j.t (th (dec i.t) j.t))'),
                              ('th', '?:(=(0 i.t) j.t (ev (dec i.t) 5))')) + '(ev:c s)')),
    ('mx5', ('[i=@ j=*]', _mx(_EV5, ('od', '?:(=(0 i.t) -.j.t (ev (dec i.t) ~>(%bout j.t)))')) + '(ev:c s)')),
    ('mx6', ('[i=@ j=*]', _mx(_EV5, ('od', '?:(=(0 i.t) -.j.t (ev (dec i.t) j.t))')) + '(ev:c s)')),
]
# The set `zero` (track X12 aim 3, 2026-12-05): inputs for the ZERO cells of `softaudit.py` (a form of
# `+run` under a goal that the committed sets compile only at an EMPTY soft map), each in or beside the soft
# loop of u7, so that the form is compiled AFTER a soft entry: under `%done` in the branch compiled after the
# loop's soft call (`_zq`: the part -.j read on every path, in the inner test, so that the call stays soft),
# under `%pick` as the test (`_zt`: tests are compiled last), in a one-bell gate `out` beside a soft call of
# `lop` (`_zout`).  Scratch names of track X12's `regx.py` kept.
_ZCALL = '$(i.s .+(i.s), j.s 5, k.s -.j.s)'
def _zq(x):
    return _lop('?:(.=(i.s 9) ?:(.=(-.j.s 8) %s -.-.j.s) %s)' % (x, _ZCALL))
def _zt(test):
    return _lop('?:(%s -.-.j.s %s)' % (test, _ZCALL))
def _zout(body):
    return (_T, _LOP + '=/  out\n        |=  s=[i=@ j=* k=*]\n        %s\n      (out [(dec i.s) j.s k.s])' % body)
ZERO_CASES = [
    # under %done after a soft entry: a second soft tail call to the loop itself (member); a soft tail
    # call of `lop` from `out` beside another (not a member); `dec` (inlined: %7, %mean) beside it
    ('a10', _lop('?:(.=(i.s 9) ?:(.=(i.s 8) $(i.s .+(.+(i.s)), j.s 6, k.s -.j.s) -.-.j.s) %s)' % _ZCALL)),
    ('a11', _zout('?:(.=(i.s 8) (lop [.+(i.s) 6 k.s]) (lop [i.s 5 k.s]))')),
    ('a12', _zout('?:(.=(i.s 8) (dec i.s) (lop [i.s 5 k.s]))')),
    # under %pick after a soft entry: a test that is a %6 (and %1), a %7, a %3, a call of `gth`
    ('a13', _zt('|(.=(i.s 9) .=(i.s 8))')),
    ('a14', _zt('=+(.+(i.s) .=(- 9))')),
    ('a15', _zt('?=(^ k.s)')),
    ('a16', _zt('(gth i.s 9)')),
    # under %done after a soft entry: %1, %4, kept atom hint, dynamic cell hint, other cell hint, %7,
    # %mean, a HARD tail call to the loop itself (a cons for the split part: +sound holds)
    ('b1', _zq('7')),
    ('b2', _zq('.+(i.s)')),
    ('b3', _zq('~>(%bout .+(i.s))')),
    ('b4', _zq('~>(%slog.[0 leaf+"hi"] .+(i.s))')),
    ('b5', _zq('~>(%x12.[i.s 0] .+(i.s))')),
    ('b6', _zq('=/(x .+(i.s) [x x])')),
    ('b7', _zq('~_([%leaf ~[`@tD`i.s]] .+(i.s))')),
    ('b9', _zq('$(i.s .+(i.s), j.s [[i.s 2] 3], k.s 0)')),
    # a hard tail call of `lop` from `out` (not a member) beside a soft one
    ('b12', _zout('?:(.=(i.s 8) (lop [i.s [[i.s 2] 3] k.s]) (lop [i.s 5 k.s]))')),
    # a HARD member call AS THE TEST (%pick), compiled after the soft call of the other branch
    ('b17b', (_T, """=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  ?
        ?:  .=(i.s 9)  =(-.-.j.s 0)
        ?:($(i.s .+(i.s), j.s [[i.s 2] 3], k.s -.j.s) $(i.s .+(i.s), j.s 5, k.s -.j.s) |)
      (lop [(dec i.s) j.s k.s])""")),
    # a SOFT member call under %next WITH A FORK (its product read by parts at a fork), beside a soft call
    # compiled first (the tail of the cons)
    ('b18', _lop('?:(.=(i.s 9) -.-.j.s [=/(x ^-(* $(i.s .+(i.s), j.s 5, k.s -.j.s)) ?:(.=(-.x 0) -.x +.x)) $(i.s .+(.+(i.s)), j.s 6, k.s -.j.s)])')),
]
# The set `finish` (track X12 aim 4, 2026-12-05): the order of `+soft-done` shows in the blocks only where two
# or more soft entries ALLOCATE in `+soft-emit` (track X10); the committed sets had at most two, and no
# allocating `%mean` entry.  g1: three soft tail calls of the loop in three branches (three tail entries, all
# allocate); g2: `order`'s y4 with a third call (two `%call` entries and a tail entry, all allocate); g5, g6: a
# `%mean` whose trap takes apart a part nothing else reads (-.k) beside a soft `%call` (both allocate).
_GCALL = '$(i.s .+(i.s), j.s 5, k.s -.j.s)'
FINISH_CASES = [
    ('g1', _lop('?:(.=(i.s 9) -.-.j.s ?:(.=(i.s 8) $(i.s .+(.+(i.s)), j.s 6, k.s -.j.s) ?:(.=(-.j.s 7) $(i.s .+(.+(.+(i.s))), j.s 7, k.s -.j.s) %s)))' % _GCALL)),
    ('g2', (_T, """=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        =/  x  ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
        =/  y  ?:(.=(k.s 1) x $(i.s .+(i.s), j.s x))
        ?:(.=(k.s 0) y $(i.s .+(i.s), j.s y))
      (lop [(dec i.s) j.s k.s])""")),
    ('g5', (_T, """=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        ?:  .=(i.s 9)  -.-.j.s
        ~_  [%%leaf ?@(-.k.s "a" "b")]
        [7 %s]
      (lop [(dec i.s) j.s k.s])""" % _GCALL)),
    ('g6', (_T, """=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        ?:  .=(i.s 9)  -.-.j.s
        [~_([%%leaf ?@(-.k.s "a" "b")] 7) %s]
      (lop [(dec i.s) j.s k.s])""" % _GCALL)),
]
for _n, _c in SOFT_CASES + ORDER_CASES + MEAN_CASES + CALL_CASES + MUTUAL_CASES + MUTSOFT_CASES + ZERO_CASES + FINISH_CASES:
    assert _n not in CASES
    CASES[_n] = _c
SOFT = [n for n, _ in SOFT_CASES]
MEAN = [n for n, _ in MEAN_CASES]
ORDER = [n for n, _ in ORDER_CASES]
CALL = [n for n, _ in CALL_CASES]
MUTUAL = [n for n, _ in MUTUAL_CASES]
MUTSOFT = [n for n, _ in MUTSOFT_CASES]
ZERO = [n for n, _ in ZERO_CASES]
FINISH = [n for n, _ in FINISH_CASES]
# The set `sweep` (track X13 aim 3, 2026-12-05, TEST ONLY): inputs for the ZERO cells of `sweepaudit.py` (a case
# of `+run-shape` under a goal that the committed sets compile in their SWEEPS only at an EMPTY soft set
# `sofs.gen`).  A node is at a non-empty soft set when a soft `%2` (or `%mean`) was compiled before it in
# `+run-shape`'s order (the formula before the subject, `r` before `q` before the test, the `q` of a `%7`
# before its `p`).  `_zq` puts a form after the loop's soft call; `_sown` pokes the loop as `(lop s)` (the
# root calls nothing else); `_sown2` adds `zz`, a loop that `+callee-pure` takes as pure; `_smz` is `_mx`
# with `zz` as one more arm (outside the SCC of `ev`, `od`).  An outside callee is COMPILED by
# `+callee-need` (first reached) after a soft call: in the `%may` sweep of a two-bell SCC whose member
# compiled second calls the other softly (`sw7`..`sw10`: which member is compiled second follows the mugs
# of the bells, so the constants were chosen by trying), or in the first `%must` sweep when the `%may`
# sweep dropped the call (`sw5`: the self call's need is none in `%may`, `top` being empty).
_SZZ = '=/  zz  |=(a=@ ?:(.=(a 0) 0 $(a 0)))\n      '
def _sown(body):
    return (_T, '=/  lop\n        |=  s=[i=@ j=* k=*]\n        ^-  *\n        %s\n      (lop s)' % body)
def _sown2(body):
    return (_T, _SZZ + '=/  lop\n        |=  s=[i=@ j=* k=*]\n        ^-  *\n        %s\n      (lop s)' % body)
def _smz(*arms):
    return _mx(*(arms + (('zz', '?:(.=(i.t 0) 0 $(i.t 0))'),)))
SWEEP_CASES = [
    # %mean with a constant trap (dec inlined), %done; %11 other cell, %next
    ('sw1', _zq('(dec i.s)')),
    ('sw2', _zq('[7 ~>(%x12.[i.s 0] .+(i.s))]')),
    # a %6 under %next whose goal forks (the continuation, compiled first, reads -.x and +.x on two branches
    # and calls the loop softly): +laze-branch (sw3), +laze-leaps and +laze-branch (sw4)
    ('sw3', _sown('=/  x  ?:(.=(i.s 9) [k.s -.-.j.s] [-.j.s 7])\n        ?:(.=(i.s 0) -.x ?:(.=(-.j.s 8) +.x %s))' % _ZCALL)),
    ('sw4', _sown('=/  x  ?:(.=(i.s 9) [k.s -.-.j.s] [k.s %s])\n        ?:(.=(i.s 0) -.x ?:(.=(-.j.s 8) +.x %s))' % (_ZCALL, _ZCALL))),
    # an atom-keyed call dropped in %may, compiled first in the first %must sweep inside the soft call's argument
    ('sw5', _sown2('?:(.=(i.s 9) ?:(.=(-.j.s 8) -.k.s -.-.j.s) $(i.s .+(i.s), j.s 5, k.s [~+(7) -.j.s]))')),
    # a tail call of an outside callee already compiled (in %may), after the soft call
    ('sw6', _sown2('?:(.=(i.s 9) ?:(.=(-.j.s 8) (zz i.s) -.-.j.s) %s)' % _ZCALL)),
    # two-bell SCC, the outside callee first reached by the member compiled second in %may, after its soft
    # call of the other: under %pick (gth inlined, its test), %done, %done with an atom key, %next
    ('sw7', ('[i=@ j=*]', _mx(_EV, ('od', '?:(=(0 i.t) (gth i.t 3) (ev (dec i.t) 5))')) + '(ev:c s)')),
    ('sw8', ('[i=@ j=*]', _smz(_EV, ('od', '?:(=(0 i.t) (zz i.t 0) (ev (dec i.t) 5))')) + '(ev:c s)')),
    ('sw9', ('[i=@ j=*]', _smz(_EV, ('od', '?:(=(0 i.t) ~+((zz i.t 0)) (ev (dec i.t) 5))')) + '(ev:c s)')),
    ('sw10', ('[i=@ j=*]', _smz(_EV, ('od', '?:(=(0 i.t) [(zz i.t 0) 7] (ev (dec i.t) 9))')) + '(ev:c s)')),
]
for _n, _c in SWEEP_CASES:
    assert _n not in CASES
    CASES[_n] = _c
SWEEP = [n for n, _ in SWEEP_CASES]
# The set `later` (track X13 aim 4, 2026-12-05, TEST ONLY): a sweep that changes what a LATER sweep finds.
# `sccloop.py`'s MEET cases `x2u` (`lt1`) and `x2d` (`lt2`) of track X2 on the registered corpus: a
# member's entry of `sure.cache` changes between sweeps, and a later compile with `keep` set (dirty, no
# need of the SCC changed since its last compile) meets it with what it finds (`+meet-sure`); in `lt2`
# the meet is `none` under an entry that is a shape (the entry moves).  No committed set had `keep` set.
_LTS = '[[a=* b=*] [c=* d=*]]'
def _lcore(arms, root):
    return (_LTS, '=/  c\n        =>  +\n        |%\n' + ''.join('        %s\n' % a for a in arms) + '        --\n      (%s:c s)' % root)
LATER_CASES = [
    ('lt1', _lcore(['++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(r s) [y -.a.s a.s -.b.s b.s c.s d.s]))',
                    '++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s ?:(.=(d.s 0) c.s (r s))))',
                    '++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.b.s =+(y=(q s) =+(z=(p s) [y z -.a.s a.s b.s c.s d.s]))))'], 'p')),
    ('lt2', _lcore(['++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(r s) [y a.s b.s c.s d.s]))',
                    '++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s ?:(.=(d.s 0) (t s) (r [[b.s a.s] [c.s d.s]]))))',
                    '++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(q s) =+(z=(p s) [y z a.s b.s c.s d.s])))',
                    '++  t  |=(s=[[a=* b=*] [c=* d=*]] ?:(.=(c.s 0) -.b.s (q [[b.s a.s] [c.s d.s]])))'], 'p')),
]
for _n, _c in LATER_CASES:
    assert _n not in CASES
    CASES[_n] = _c
LATER = [n for n, _ in LATER_CASES]
# The sets `never` and `hot` (track X14 aim 1, 2026-12-05, TEST ONLY): the cells that NO record of the registered
# sets met (`sweepaudit.py` for `+run-shape`, `softaudit.py` for `+run`), each built after the soft call of the
# loop of u7 (`_zq`), so that it is compiled at an empty and at a non-empty soft set.  `ha1`, `ha2`: an `%11`
# whose atom tag is not `hint-static` (lines 4578, 4303: only its body is compiled), under `%done` / `%next`.
# `mt1`, `mt2`: a `%mean` whose COMPUTED trap is sound (`~_  p` is `|.(p)`, the clue the cons `[[1 bat] [0 1]]`;
# `+sound-far` holds when the trap reads its context whole, `+`, or nothing, `!!`).  `kb3`, `kb4`: a `%6` by
# `+kerf` because its goal is BIG (more than `lazy-max` nodes, lines 4538, 4208): both passes cap the product of
# a `%6` at `lazy-max` (4547, 4277), so the goal is made of n fork trees of depth d read side by side after it
# (`_ktree`: leaf i reads axis 2^d+i of `x`, no two leaves alike, so `+leap` moves nothing).  The fourth cell,
# a `%mean` whose CONSTANT trap's argument is soft, cannot be reached (4603: its need is `[%none ~]`, and
# `+sound-far` is `&` at it, 7777).  `hot` (run with `sccreal.py --hot`: a driver for the ring of `dec` in
# `jets-hot`): `hj1` a call of `dec` after the soft call, `hj2` in the soft call's argument; a hot callee is
# never compiled and never inlined, its sure need is `[%none ~]` (3998, 4492).
def _ktree(d, ax, k):
    if d == 0:
        return '+%d.x' % ax
    k[0] += 1
    return '?:(.=(i.s %d) %s %s)' % (k[0], _ktree(d - 1, 2 * ax, k), _ktree(d - 1, 2 * ax + 1, k))
def _kbig(d, n, start):
    k = [start]
    return _zq('=/(x ?:(.=(i.s 7) [j.s k.s] [k.s j.s]) [%s])' % ' '.join(_ktree(d, 1, k) for _ in range(n)))
NEVER_CASES = [
    ('ha1', _zq('~>(%x14 .+(i.s))')),
    ('ha2', _zq('[7 ~>(%x14 .+(i.s))]')),
    ('mt1', _zq('~_(+ .+(i.s))')),
    ('mt2', _zq('~_(!! .+(i.s))')),
    ('kb3', _kbig(5, 10, 100)),
    ('kb4', _kbig(6, 6, 410)),
]
HOT_CASES = [
    ('hj1', _zq('(dec i.s)')),
    ('hj2', _lop('?:(.=(i.s 9) -.-.j.s $(i.s (dec i.s), j.s 5, k.s -.j.s))')),
]
# The set `unreach` (track X14 aim 3, 2026-12-05, TEST ONLY): calls whose callee the pill NEVER compiles (track
# K54 1.1: a DROPPED call, line 3966, the callee pure and its product unused; a call with a CELL memo key, line
# 3985) where the callee is not trivial: an SCC of two members, or a callee with a soft call of its own.
# REACHED: `ur3` memoizes under a cell key a call into the SCC of `ev` and `od`, `ur4` a call of the soft loop
# `lop` (the callee makes a soft call of `lop`); `k54facts.py`: neither callee is compiled, the forced
# `(callee-need b-callee)` returns at both.  NOT DROPPED (kept as tried): `ur1` / `ur2` (keyless / atom key) call
# `pa`, which calls `pb`, which calls `pa`: a member of a recursive SCC is never pure (`+eval-finalized` reads
# the other members' entries, put as `[nomm | |]`, lines 1902-1905, in one pass, 1918-1927; a `%2` is pure only
# if its callee is, 1990), so the call is compiled; `ur5` drops `pc`, whose call of `pd` would be soft by its
# `%spot` hints, but `+inlined` puts both bodies in place (3345-3352): no call is left.
def _ucore(typ, arms, body):
    return (typ, '=/  c\n        =>  +\n        |%\n' + ''.join('        %s\n' % a for a in arms) +
            '        --\n      ' + body)
_PAB = ['++  pa  |=(t=[i=@ j=*] ^-(* (pb t)))', '++  pb  |=(t=[i=@ j=*] ^-(* (pa t)))']
UNREACH_CASES = [
    ('ur1', _ucore('[i=@ j=*]', _PAB, '=+((pa:c s) i.s)')),
    ('ur2', _ucore('[i=@ j=*]', _PAB, '=+(~+((pa:c s)) i.s)')),
    ('ur3', ('[i=@ j=*]', _mx(_EV, ('od', '?:(=(0 i.t) j.t (ev (dec i.t) 5))')) + '~>(%memo.[1 2] (ev:c s))')),
    ('ur4', (_T, _LOP + '~>(%memo.[1 2] (lop [i.s 5 k.s]))')),
    ('ur5', _ucore(_T, ['++  pd  |=(u=[a=* b=*] [b.u a.u])', '++  pc  |=(t=[i=@ j=[a=* b=*]] !:((pd j.t)))'],
                   '=+((pc:c [i.s [j.s k.s]]) i.s)')),
]
for _n, _c in NEVER_CASES + HOT_CASES + UNREACH_CASES:
    assert _n not in CASES
    CASES[_n] = _c
NEVER = [n for n, _ in NEVER_CASES]
HOT = [n for n, _ in HOT_CASES]
UNREACH = [n for n, _ in UNREACH_CASES]
# The set `cold` (track X15, 2026-12-05, TEST ONLY): the inputs of the histories of `coldsure.py` (is every
# `nary.cache` / `sure.cache` entry of a reached state the cold compile's?).  `xk1`..`xk4`: the loop of `_LOP`
# called with three different knowledges of its sample (`xk2` is `ur4` without the memo key, so the SCC `ur4`
# leaves analysed and uncompiled is the one `xk2` compiles), and one root calling two of them.  `xd1`: the SCC
# of `mx1` / `ur3` called with `j` known.  `xz8`, `xz10`: the outside callee `zz` of `sw8` / `sw10` (first
# compiled inside the `%may` sweep of `ev`, `od`) poked directly with the same sock.  `xa1`: `dec` and `add`
# with one argument known.
XCORE = _mx(_EV, ('od', '?:(=(0 i.t) j.t (ev (dec i.t) 5))'))
COLD_CASES = [
    ('xk1', (_T, _LOP + '(lop s)')),
    ('xk2', (_T, _LOP + '(lop [i.s 5 k.s])')),
    ('xk3', (_T, _LOP + '(lop [i.s j.s 7])')),
    ('xk4', (_T, _LOP + '[(lop s) (lop [i.s 5 k.s])]')),
    ('xd1', ('[i=@ j=*]', XCORE + '(ev:c [i.s 5])')),
    ('xz8', ('[i=@ j=*]', _smz(_EV, ('od', '?:(=(0 i.t) (zz i.t 0) (ev (dec i.t) 5))')) + '(zz:c [i.s 0])')),
    ('xz10', ('[i=@ j=*]', _smz(_EV, ('od', '?:(=(0 i.t) [(zz i.t 0) 7] (ev (dec i.t) 9))')) + '(zz:c [i.s 0])')),
    ('xa1', ('[@ @]', '[(dec -.s) (add -.s 7)]')),
]
for _n, _c in COLD_CASES:
    assert _n not in CASES
    CASES[_n] = _c
COLD = [n for n, _ in COLD_CASES]
DEFAULT = ['dec', 'add', 'sub', 'mul', 'lent', 'flop', 'weld', 'turn', 'sum', 'arms1', 'arms2', 'ucore',
           'u1', 'u2', 'u3', 'u3b', 'u3c', 'u4', 'u5', 'u6', 'jam', 'cue', 'mink', 'scot', 'ream']

DRIVER_HEAD = r'''::  Track X3 (2026-12-04): written by regcorpus.py --driver; run with runhoonreg.sh and a
::  library of regcorpus.py as RUNHOON_LIB.  Case %boot registers hoon.hoon's layers; the
::  other cases call gates of hoon.hoon through their arms on the known core, one state.
::
~&  [%x3same =(ride .*(0 hoon-fol))]
=/  hc  ..ride
=/  bus=sock  [[| &] [0 hc]]
=/  cases=(list [nam=@tas bus=sock fol=*])
  :~  [%boot [& 0] hoon-fol]
'''
DRIVER_TAIL = r'''  ==
=/  ringed
  |=  [m=(map bell straight) c=(map bell ring)]
  ^-  @ud
  (lent (skim ~(tap by m) |=([b=bell *] (~(has by c) b))))
|-  ^-  @
?~  cases
  =/  rung  -:(ska-cole-settle long-ska.state ~(key by jets-hot.state))
  ~&  ^-  *
      :*  %x3fin
          ~(wyt by code.long-ska.state)
          ~(wyt by call.cole.jets.long-ska.state)
          ~(wyt by nary.cache.state)
          (ringed nary.cache.state call.cole.jets.long-ska.state)
          ~(wyt in rung)
      ==
  0
~&  ^-(* [%case nam.i.cases])
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [bus.i.cases ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
~&  [%x3paths nam.i.cases (turn new |=([pax=path tem=sock clue=*] pax))]
~&  ^-  *
    :*  %x3reg  nam.i.cases  (lent new)
        ~(wyt by code.long-ska.state)
        ~(wyt by call.cole.jets.long-ska.state)
        (~(has by call.cole.jets.long-ska.state) func)
        ~(wyt by pend.jets.long-ska.state)
    ==
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
~&  ^-  *
    :*  %x3end  nam.i.cases
        ~(wyt by nary.cache.state)
        (ringed nary.cache.state call.cole.jets.long-ska.state)
        ~(wyt by mono.cache.state)
        ~(wyt by jets-hot.state)
    ==
$(cases t.cases)
'''


SMALLSET = ['dec', 'add', 'sub', 'mul', 'lent', 'flop', 'weld', 'turn', 'sum', 'arms1', 'arms2', 'ucore',
            'u1', 'u2', 'u3', 'u3b', 'u3c', 'u4', 'u5', 'u6']
#  the boot poke, as text for `softrun.py --pre`
BOOT = r'''::  regcorpus.py: the boot poke (hoon.hoon's layers registered); needs runhoonreg.sh
=.  state
  =/  fol=*  hoon-fol
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[& 0] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
  ~&  [%x3paths %boot (turn new |=([pax=path tem=sock clue=*] pax))]
  state
'''
#  softrun.py cases that need NO boot: the core is a root registration made by the gate's own body
#  (sample `[i=@ j=* k=*]`, the pool of softrun.py)
SOFTREG = [
    ('ra', '''=/  cor
          =>  ~
          ~%  %ra  ~  ~
          |%
          ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))
          --
        (g:cor s)'''),
    ('rb', '''=/  cor
          =>  ~
          ~%  %rb  ~  ~
          |%
          ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))
          --
        (g:cor s)'''),
    ('rc', '''=/  cor
          =>  ~
          ~%  %rc  ~  ~
          |%
          ++  g  ~/  %g  |=(n=@ ?:(.=(n 0) 0 [n $(n 0)]))
          --
        =/  h  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [(g:cor i.s) -.-.j.s] $(i.s .+(i.s), j.s 5, k.s -.j.s))))
        (h s)'''),
    ('rd', '''=/  rt
          =>  ~
          ~%  %rr  ~  ~
          |%
          ++  x  0
          --
        =/  cor
          =>  rt
          ~%  %rd  +>  ~
          |_  s=[i=@ j=* k=*]
          ++  ent  lop
          ++  lop  ?:(.=(i.s 9) -.-.j.s lop(i.s .+(i.s), j.s 5, k.s -.j.s))
          --
        ~(ent cor s)'''),
    ('re', '''=/  cor
          =>  ~
          ~%  %re  ~  ~
          |%
          ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ~|(%boom ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
          --
        (g:cor s)'''),
    ('rf', '''=/  cor
          =>  ~
          ~%  %rf  ~  ~
          |%
          ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ~_([%leaf ~[i.s]] ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
          --
        (g:cor s)'''),
    ('rg', '''=/  cor
          =>  ~
          !:
          ~%  %rg  ~  ~
          |%
          ++  a  ~/  %a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
          ++  b  ~/  %b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y)))
          --
        (b:cor i.s j.s)'''),
    ('rh', '''=/  cor
          =>  ~
          !:
          ~%  %rh  ~  ~
          |%
          ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))
          --
        (g:cor s)'''),
]


def softrun_cases(kind):
    """The text for `softrun.py OUTDIR --cases FILE`: `small` (root registrations inside the
    gate, no boot), `pess` (the six pessimizing cores of ringmove.py's set `fast`, for `--set
    pess --cases`), `hoon` (gates of hoon.hoon and the cases `u..` of this script through their
    arms: needs `--pre` with the boot poke and runhoonreg.sh)."""
    out = ''
    if kind == 'small':
        for n, body in SOFTREG:
            out += '      :-  %%%s\n        =>  ~\n        |=  s=[i=@ j=* k=*]\n        %s\n' % (n, body)
    elif kind == 'pess':
        import os
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import ringmove as RM
        for nam, lab, arms in RM.CORES:
            out += '      :-  %%%s\n        =>  ~\n        |=  %s\n        =/  cor\n%s        (p:cor s)\n' % (
                nam, RM.SAMP, RM.core_src(lab, arms, '          '))
    else:
        names = ('dec', 'add', 'sub', 'mul', 'lent', 'flop', 'weld', 'sum', 'arms1', 'arms2', 'ucore', 'u1',
                 'u3', 'u3b', 'u3c', 'u4', 'u5', 'u6')
        if kind == 'reg':   # track S2: every case of DEFAULT (the registered corpus of rawinvdump.py)
            names = DEFAULT
        for n in names:
            typ, exp = CASES[n]
            exp = exp.replace('\n      ', '\n        ')
            out += '      :-  %%%s\n        =>  ..ride\n        |=  s=%s\n        =>  [s=s +>]\n        %s\n' % (n, typ, exp)
    return out


def gatefields_cases(names=None):
    """The text for `gatefields.py OUTDIR --cases FILE`: one case, the boot poke as a `%full`,
    then the small cases of this script as steps `%k` (the core known, the sample unknown)."""
    out = '=/  hc  ..ride\n=/  cases=(list [nam=@tas every=@ud steps=(list step)])\n  :~  :+  %regs  1\n      ^-  (list step)\n      :~  [%f 0 hoon-fol]\n'
    for n in (names or SMALLSET):
        typ, exp = CASES[n]
        exp = exp.replace('\n      ', '\n          ')
        out += '          :+  %%k  hc\n          =>  [hc s=*%s]\n          !=\n          =>  [s=s -]\n          %s\n' % (typ, exp)
    return out + '      ==\n  ==\n'


def driver(names):
    out = DRIVER_HEAD
    for n in names:
        typ, exp = CASES[n]
        out += '      :+  %%%s  bus\n      =>  [s=*%s hc]\n      !=\n      %s\n' % (n, typ, exp)
    return out + DRIVER_TAIL


# ---------------------------------------------------------------- reading a run
def atom(s):
    return int.from_bytes(s.encode(), 'little')


def dots(n):
    return f'{n:,}'.replace(',', '.')


def cord(n):
    s = b''
    while n:
        s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


NAMES = ('x3u', 'x3m', 'x3c', 'x3p', 'x3n', 'x3s', 'x3q', 'x3t', 'x3i', 'x3j', 'case', 'x3reg', 'x3end',
         'x3fin', 'k26a', 'k26b')
TAGS = {dots(atom(t)): t for t in NAMES}


def parse(t):
    toks = re.findall(r'\[|\]|[0-9.]+|~', t)
    pos = [0]

    def one():
        x = toks[pos[0]]; pos[0] += 1
        if x == '[':
            xs = []
            while toks[pos[0]] != ']':
                xs.append(one())
            pos[0] += 1
            r = xs[-1]
            for y in reversed(xs[:-1]):
                r = (y, r)
            return r
        if x == '~':
            return 0
        return int(x.replace('.', ''))
    return one()


def lst(n):
    out = []
    while n != 0:
        out.append(n[0]); n = n[1]
    return out


def tup(n, k):
    out = []
    for _ in range(k - 1):
        out.append(n[0]); n = n[1]
    return out + [n]


def events(path):
    """The raw records of this script (and `[%case nam]`, `%k26a`, `%k26b`), first evaluation."""
    ls = []; cur = None; dep = 0; keep = False
    for l in open(path, errors='replace'):
        l = l.rstrip('\n')
        if cur is None:
            if not l.startswith('['):
                continue
            m = re.match(r'\[\s*([0-9.]+)', l)
            keep = bool(m) and m.group(1) in TAGS
            cur = ''
        if keep:
            cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep <= 0:
            if keep:
                ls.append(cur.strip())
            cur = None; dep = 0
    h = len(ls) // 2
    twice = bool(h) and len(ls) % 2 == 0 and ls[:h] == ls[h:]
    if twice:
        ls = ls[:h]
    out = []
    for l in ls:
        n = parse(l)
        out.append((TAGS[dots(n[0])], n[1]))
    return out, twice


Y = lambda v: v == 0
KINDS = ['unary', 'one', 'final', 'sweep', 'inlined']


def load(path):
    """Per kind: compiles [(case, S, b, ring, [static call])] and dynamic records.  `path` may
    end in `:+P` (only the cases whose name starts with P) or `:-P` (all but those)."""
    flt = None
    m = re.match(r'(.*):([+-])(\w+)$', path)
    if m:
        path, flt = m.group(1), (m.group(2) == '+', m.group(3))
    evs, twice = events(path)
    if flt:
        keep, out = True, []
        for tag, a in evs:
            if tag == 'case':
                keep = cord(a).startswith(flt[1]) == flt[0]
            if keep or tag == 'x3fin':
                out.append((tag, a))
        evs = out
    case = '-'
    R = {'cases': [], 'twice': twice, 'comp': defaultdict(list), 'dyn': defaultdict(list),
         'drop': defaultdict(list), 'mean': defaultdict(list), 'inl': [], 'inlj': [], 'reg': [],
         'end': [], 'fin': None, 'k26': [], 'name': {}}
    one = {}                      # (S, b) -> the bell is compiled as a one-bell SCC
    pend = []                     # n-ary dynamic records wait for the kind of their compile
    for tag, a in evs:
        if tag == 'case':
            case = cord(a); R['cases'].append(case)
        elif tag == 'x3u':
            s, b, ring, calls = tup(a, 4)
            R['comp']['unary'].append((case, s, b, Y(ring), stat(calls)))
        elif tag == 'x3m':
            s, b, mode, o, ring, rin, calls = tup(a, 7)
            if rin != 0:
                R['name'][b] = ringname(rin)
            mode = cord(mode)
            k = 'sweep' if mode != 'done' else 'one' if Y(o) else 'final'
            one[(s, b)] = Y(o)
            R['comp'][k].append((case, s, b, Y(ring), stat(calls)))
        elif tag == 'x3c':
            mono, s, b, c, key, sof, ring, hot, ins, tail, rin = tup(a, 11)
            if rin != 0:
                R['name'][c] = ringname(rin)
            d = dict(case=case, S=s, b=b, c=c, key=key, sof=Y(sof), ring=Y(ring), hot=Y(hot),
                     ins=Y(ins), tail=Y(tail))
            pend.append(('dyn', Y(mono), d))
        elif tag == 'x3p':
            mono, s, b, c, key, ring = tup(a, 6)
            pend.append(('drop', Y(mono), dict(case=case, S=s, b=b, c=c, key=key, ring=Y(ring))))
        elif tag == 'x3n':
            mono, s, b, c, konst, ring, ins = tup(a, 7)
            pend.append(('mean', Y(mono), dict(case=case, S=s, b=b, c=c, konst=Y(konst), ring=Y(ring),
                                               ins=Y(ins))))
        elif tag == 'x3s':
            s, b, c, key, sof, ring, ins = tup(a, 7)
            R['dyn']['sweep'].append(dict(case=case, S=s, b=b, c=c, key=key, sof=Y(sof), ring=Y(ring),
                                          hot=False, ins=Y(ins), tail=False))
        elif tag == 'x3q':
            s, b, c, key, ring = tup(a, 5)
            R['drop']['sweep'].append(dict(case=case, S=s, b=b, c=c, key=key, ring=Y(ring)))
        elif tag == 'x3t':
            s, b, c, konst, ring, ins = tup(a, 6)
            R['mean']['sweep'].append(dict(case=case, S=s, b=b, c=c, konst=Y(konst), ring=Y(ring),
                                           ins=Y(ins)))
        elif tag == 'x3i':
            b, c, key, safe, ring = tup(a, 5)
            R['inl'].append(dict(case=case, b=b, c=c, key=key, safe=Y(safe), ring=Y(ring)))
        elif tag == 'x3j':
            b, c, ring = tup(a, 3)
            R['inlj'].append(dict(case=case, b=b, c=c, ring=Y(ring)))
        elif tag == 'x3reg':
            R['reg'].append(tup(a, 6))
        elif tag == 'x3end':
            R['end'].append(tup(a, 5))
        elif tag == 'x3fin':
            R['fin'] = tup(a, 5)
        elif tag in ('k26a', 'k26b'):
            R['k26'].append((tag, case, a))
    for what, mono, d in pend:
        k = 'unary' if mono else 'one' if one.get((d['S'], d['b'])) else 'final'
        R[what][k].append(d)
    return R


def ringname(rin):
    """`[~ path axe]` as `/a/b/c 2`."""
    path, axe = rin[1]
    return '/' + '/'.join(cord(k) for k in lst(path)) + ' %d' % axe


def stat(calls):
    out = []
    for c in lst(calls):
        v = tup(c, 5)
        out.append(dict(c=v[0], mean=Y(v[1]), key=v[2], ins=Y(v[3]), ring=Y(v[4])))
    return out


def summ(args):
    print('regcorpus.py --sum: calls to RINGED bells (an entry of `call.cole`) per compile kind, by')
    print('execution; `jets-hot` is `~` in every run.  Kinds: unary (`+compile-unary`, `mono` `&`),')
    print('one (`%done` compile of a bell alone in its SCC, no self call), final (`%done` compile of a')
    print('member of a swept SCC), sweep (`%may` / `%must`), inlined (the walk of `+inlined` on a miss).')
    print()
    print('comp    compiles of the kind;  self  of those, the bell compiled has a ring itself;')
    print('        cw  of those, the nomm has at least one direct call to a ringed bell')
    print('STATIC  the nomm the compile gets (unary: the table nomm; the others: `+inlined`\'s):')
    print('  calls   direct calls `[%2 p q [~ c k]]`;  ring  to a ringed c;  k0 k1 k2  of those with')
    print('          no memo key / an atom key / a cell key;  mem  the ringed c is in the SCC')
    print('  means   `%mean`s;  ring  the trap bell is ringed')
    print('COMPILED  what `+run` (`+run-shape` in a sweep) does with the call:')
    print('  calls   direct calls compiled (not dropped);  ring  to a ringed callee, k0 k1 k2 as above')
    print('  sof&    ringed, `sof` `&` (unary: the push only; n-ary: a SOFT CALL through a ring,')
    print('          `+soft-new` gets `rin`);  tail  of those in tail position (`%jsf`)')
    print('  sof|    ringed, `sof` `|`')
    print('  drop    direct calls dropped (pure callee, product unused);  ring  ringed')
    print('  means   `%mean`s that reach `+callee-need` (no constant product);  ring  ringed trap bell')
    print('inlined: looked = direct calls `+inlined` looks at, ring = to a ringed callee, repl = calls it')
    print('replaces by the callee\'s nomm, ring = the replaced callee is ringed (its ring is then gone')
    print('from the caller: the callee\'s `%fast`-free body runs in line)')
    print()
    wit = OrderedDict()
    tot = Counter()
    lines = []
    for ix, arg in enumerate(args):
        name, path = arg.split('=', 1)
        R = load(path)
        print('== %s%s' % (name, '' if R['twice'] else '   (one evaluation)'))
        if R['reg']:
            print('   case           registered  code  call.cole  root-ringed  nary  nary-ringed  mono')
            ends = {e[0]: e for e in R['end']}
            for r in R['reg']:
                e = ends.get(r[0])
                print('   %-14s %10d %5d %10d %12s %5s %12s %5s' % (
                    cord(r[0]), r[1], r[2], r[3], 'yes' if Y(r[4]) else 'no',
                    e[1] if e else '-', e[2] if e else '-', e[3] if e else '-'))
            if R['end']:
                print('   jets-hot entries at the end of every case: %s' % sorted(set(e[4] for e in R['end'])))
            if R['fin']:
                f = R['fin']
                print('   at the end: code %d, call.cole %d, nary %d (%d ringed); a `[%%jets ~]` would ring %d more' % tuple(f))
        print('   %-8s %5s %5s %5s | %6s %5s %4s %3s %3s %4s %5s %4s | %6s %5s %4s %3s %3s %5s %4s %5s %5s %4s %5s %4s' % (
            'kind', 'comp', 'self', 'cw', 'calls', 'ring', 'k0', 'k1', 'k2', 'mem', 'means', 'ring',
            'calls', 'ring', 'k0', 'k1', 'k2', 'sof&', 'tail', 'sof|', 'drop', 'ring', 'means', 'ring'))
        keyed = {}
        for k in KINDS[:4]:
            comps = R['comp'][k]
            sc = [(c, x) for c in comps for x in c[4]]
            sd = [x for x in sc if not x[1]['mean']]
            sdr = [x for x in sd if x[1]['ring']]
            sm = [x for x in sc if x[1]['mean']]
            smr = [x for x in sm if x[1]['ring']]
            dy = R['dyn'][k]
            dyr = [d for d in dy if d['ring']]
            dr = R['drop'][k]
            mn = [d for d in R['mean'][k] if not d['konst']]
            mnr = [d for d in mn if d['ring']]
            row = [len(comps), sum(c[3] for c in comps),
                   sum(any(x['ring'] and not x['mean'] for x in c[4]) for c in comps),
                   len(sd), len(sdr), sum(x[1]['key'] == 0 for x in sdr), sum(x[1]['key'] == 1 for x in sdr),
                   sum(x[1]['key'] == 2 for x in sdr), sum(x[1]['ins'] for x in sdr), len(sm), len(smr),
                   len(dy), len(dyr), sum(d['key'] == 0 for d in dyr), sum(d['key'] == 1 for d in dyr),
                   sum(d['key'] == 2 for d in dyr), sum(d['sof'] for d in dyr),
                   sum(d['sof'] and d['tail'] for d in dyr), sum(not d['sof'] for d in dyr),
                   len(dr), sum(d['ring'] for d in dr), len(mn), len(mnr)]
            print('   %-8s %5d %5d %5d | %6d %5d %4d %3d %3d %4d %5d %4d | %6d %5d %4d %3d %3d %5d %4d %5d %5d %4d %5d %4d' % ((k,) + tuple(row)))
            keyed[k] = (sum(x[1]['key'] == 1 for x in sd), sum(x[1]['key'] == 2 for x in sd))
            for i, v in enumerate(row):
                tot[(name, k, i)] += v
            # smallest inputs: the first case of the run, then the fewest calls in the nomm
            order = {c: i for i, c in enumerate(R['cases'])}
            size = {}
            for c in comps:
                size.setdefault((c[1], c[2]), len(c[4]))

            def note(key, case, s, b, c):
                kk = (ix, order.get(case, -1), size.get((s, b), 0), name, case, b, c, R['name'].get(b), R['name'].get(c))
                if (k, key) not in wit or kk < wit[(k, key)]:
                    wit[(k, key)] = kk
            for c in comps:
                if c[3]:
                    note('the bell compiled has a ring', c[0], c[1], c[2], c[2])
            for c, x in sdr:
                note('static direct call to a ringed bell', c[0], c[1], c[2], x['c'])
            for c, x in smr:
                note('static `%mean` with a ringed trap bell', c[0], c[1], c[2], x['c'])
            for d in dyr:
                note('compiled direct call to a ringed bell, sof %s%s' % (
                    '&' if d['sof'] else '|', '' if d['key'] == 0 else ', memo key'), d['case'], d['S'], d['b'], d['c'])
            for d in mnr:
                note('compiled `%mean` with a ringed trap bell', d['case'], d['S'], d['b'], d['c'])
            for d in dr:
                if d['ring']:
                    note('dropped direct call to a ringed bell', d['case'], d['S'], d['b'], d['c'])
        print('   memo-keyed direct calls in the nomms (atom key, cell key), ringed or not: ' + ', '.join(
            '%s %d %d' % (k, keyed[k][0], keyed[k][1]) for k in KINDS[:4]))
        sw = defaultdict(list)
        for c in R['comp']['sweep']:
            sw[(c[0], c[1])].append(c)
        print('   swept SCCs: %d; with a ringed member: %d; with a direct call to a ringed bell in a sweep nomm: %d' % (
            len(sw), sum(any(c[3] for c in v) for v in sw.values()),
            sum(any(x['ring'] and not x['mean'] for c in v for x in c[4]) for v in sw.values())))
        il = R['inl']; ij = R['inlj']
        print('   inlined: looked %d, ring %d (keyless and safe %d); repl %d, ring %d' % (
            len(il), sum(d['ring'] for d in il), sum(d['ring'] and d['key'] == 0 and d['safe'] for d in il),
            len(ij), sum(d['ring'] for d in ij)))
        order = {c: i for i, c in enumerate(R['cases'])}
        for d in ij:
            if d['ring']:
                kk = (ix, order.get(d['case'], -1), 0, name, d['case'], d['b'], d['c'], R['name'].get(d['b']), R['name'].get(d['c']))
                if ('inlined', 'a ringed callee replaced by its nomm') not in wit or kk < wit[('inlined', 'a ringed callee replaced by its nomm')]:
                    wit[('inlined', 'a ringed callee replaced by its nomm')] = kk
        print()
    print('first inputs (the first corpus given, its first case, the member with the fewest calls):')
    for (k, key), kk in wit.items():
        nm = lambda b, n: '%d%s' % (b, ' (%s)' % n if n else '')
        print('  %-7s %-58s %s, case %s, bell %s, callee %s' % (k, key + ':', kk[3], kk[4], nm(kk[5], kk[7]), nm(kk[6], kk[8])))


def k26(path):
    """softcall.py's conjuncts at every soft call (`sof` `&`) of an n-ary compile."""
    R = load(path)
    kind = {}
    for k in ('one', 'final'):
        for c in R['comp'][k]:
            kind[(c[1], c[2])] = k
    ring_of = {}
    for k in ('one', 'final'):
        for d in R['dyn'][k]:
            ring_of[(d['S'], d['b'], d['c'])] = d['ring']
    A = {}
    rows = []
    for tag, case, a in R['k26']:
        if tag == 'k26a':
            v = tup(a, 10)
            A[tuple(v[:3])] = v
        else:
            v = tup(a, 11)
            a0 = A.get(tuple(v[:3]))
            rows.append((case, kind.get((v[0], v[1]), '?'), a0, v))
    print('regcorpus.py --k26: the prints of softcall.py at every keyless direct call compiled at `mono` `|`')
    print('(%d), and the conjuncts of `SoftCallOk` at those with `sof` `&` (the soft calls), per compile kind.' % len(rows))
    for k in ('one', 'final'):
        soft = [r for r in rows if r[1] == k and Y(r[3][3])]
        print()
        print('kind %s: %d keyless calls, %d soft' % (k, sum(r[1] == k for r in rows), len(soft)))
        if not soft:
            continue
        f = lambda p: sum(1 for r in soft if p(r))
        n = len(soft)
        print('  the goal is `%%done` (a soft TAIL call)                    %d of %d' % (f(lambda r: Y(r[2][3])), n))
        print('  the nomm is `[%%2 [%%0 1] [%%1 f] ..]`                        %d' % f(lambda r: Y(r[3][4])))
        print('  the callee has a code entry                               %d' % f(lambda r: Y(r[2][4])))
        print('  NO RING (`rin` is `~`, no `call.cole` entry)              %d' % f(lambda r: Y(r[2][5])))
        print('  the callee is outside `scc`                               %d' % f(lambda r: not Y(r[2][6])))
        print('  `nary.cache` has the callee before `+callee-need`         %d' % f(lambda r: Y(r[2][7])))
        print('  `+callee-need` returned the cache it got                  %d' % f(lambda r: Y(r[3][10])))
        print('  `b-sur` is `+callee-sure` of the callee                   %d' % f(lambda r: Y(r[3][7])))
        print('  `soft.gen` is `~` when the call is compiled               %d' % f(lambda r: Y(r[2][9])))
        tailsoft = [r for r in soft if Y(r[2][3]) and Y(r[3][4]) and not Y(r[2][6])]
        n = len(tailsoft)
        g = lambda p: sum(1 for r in tailsoft if p(r))
        print('  of those, soft TAIL calls of the call shape of the class `SoftChainOk2` (goal `%done`,')
        print('  `[%%2 [%%0 1] [%%1 f] ..]`, callee outside `scc`): %d; at them:' % n)
        print('    NO RING                                                 %d of %d' % (g(lambda r: Y(r[2][5])), n))
        print('    `nary.cache` has the callee before `+callee-need`       %d' % g(lambda r: Y(r[2][7])))
        print('    `b-sur` is `+callee-sure` of the callee                 %d' % g(lambda r: Y(r[3][7])))
        print('    `soft.gen` is `~` when the call is compiled             %d' % g(lambda r: Y(r[2][9])))
        for r in tailsoft:
            if not Y(r[2][5]):
                print('    with a ring: case %s, bell %d calls %d (%s)' % (r[0], r[3][1], r[3][2], R['name'].get(r[3][2])))
        for r in soft:
            if not Y(r[2][5]) and not Y(r[2][6]):
                print('  soft call with a ring, callee outside `scc`: case %s, bell %d calls %d (%s), tail %s' % (
                    r[0], r[3][1], r[3][2], R['name'].get(r[3][2]), 'yes' if Y(r[2][3]) else 'no'))


if __name__ == '__main__':
    if sys.argv[1] == '--driver':
        names = DEFAULT
        if '--small' in sys.argv:
            names = [n for n in DEFAULT if n != 'ream']
        if '--cases' in sys.argv:
            names = sys.argv[sys.argv.index('--cases') + 1].split(',')
        open(sys.argv[2], 'w').write(driver(names))
    elif sys.argv[1] == '--softrun-cases':
        open(sys.argv[3], 'w').write(softrun_cases(sys.argv[2]))
        if sys.argv[2] in ('hoon', 'reg'):
            open(sys.argv[4], 'w').write(BOOT)
    elif sys.argv[1] == '--gatefields-cases':
        open(sys.argv[2], 'w').write(gatefields_cases(sys.argv[3].split(',') if len(sys.argv) > 3 else None))
    elif sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    elif sys.argv[1] == '--k26':
        k26(sys.argv[2])
    elif sys.argv[1] == '--show':
        R = load(sys.argv[2])
        for k in KINDS[:4]:
            for c in R['comp'][k]:
                if c[0] == sys.argv[3]:
                    print('%s compile of %d (SCC %d)%s: %s' % (k, c[2], c[1], ', ringed' if c[3] else '', ' '.join(
                        '%d%s%s%s' % (x['c'], '/mean' if x['mean'] else '', '/ring' if x['ring'] else '',
                                      '/mem' if x['ins'] else '') for x in c[4]) or '-'))
            for what in ('dyn', 'drop', 'mean'):
                for d in R[what][k]:
                    if d['case'] == sys.argv[3]:
                        print('  %s %s: %s' % (k, what, ' '.join('%s=%s' % kv for kv in d.items() if kv[0] != 'case')))
        for d in R['inl'] + R['inlj']:
            if d['case'] == sys.argv[3]:
                print('  inlined: %s' % ' '.join('%s=%s' % kv for kv in d.items() if kv[0] != 'case'))
    else:
        src = open(sys.argv[1]).read()
        for anchor, prt, where in PATCHES:
            assert src.count(anchor) == 1, (anchor, src.count(anchor))
            src = src.replace(anchor, prt + anchor if where == 'b' else anchor + prt)
        open(sys.argv[2], 'w').write(src)
