#!/usr/bin/env python3
"""capmeet.py (track X18, 2026-12-06, TEST ONLY): an instrumented copy of the library that counts
how close a compile comes to the crash of `sure-loop` in `+coerce-lazy` (W14's `CovNode`).

  capmeet.py IN.hoon OUT.hoon      IN: the PATCHED library (coord/covfix/nock-compilation.hoon),
                                  whose new paths of sure-loop are exactly the old crash paths,
                                  or the unpatched one (desk/): %x18d then prints right before
                                  the crash (`up` is %.n there: not computed)

Prints (one ~& each; the tags are typed, the shapes as $x18-sh: %n none, %t this, [%b h t], [h t]):
  [%x18a regs single cel]   every split-max cap of +msg-need-ord (memo misses only: it has ~+):
                            the registers of the split, the side that is this/none (%t / %n),
                            whether every split node lies under a cell of `less`
  [%x18m mug ring size fol]  `member` of +compile-scc-in at mode %done (context of what follows): its
                            ring in call.cole, the bytes of the jam of its formula, the formula
                            when that is at most 64 bytes
  [%x18o i log]             a step `i` of +inter2-orig whose MSG (+msg-need-ord-fix-aware, re-run by
                            the twin x18-fixa with a log) capped or met an atom `less`:
                            log items [%cap axe regs single] / [%unk axe less] / [%spl axe regs]
                            (%spl: a split of a known skeleton within split-max, nested ones too)
  [%x18b i n meets sh]      a step of +inter2-orig whose +uni-need-ord of acc and MSG meets a %this
                            with a cell / %both: per meet [axe side kind twin incap bn oregs]:
                            side %a (acc is %this) / %b (the MSG is %this); kind of the other side;
                            twin: the same side at axe in +inter2-orig recomputed with NO cap
                            (%split / %none: the %this came from a cap); incap: axe is a cap of
                            this step's MSG; bn: %both nodes with a %none part in the join there;
                            sh: [acc msg] when small (<= 24 registers), else their register counts
  [%x18c i n rows]          a step `i` of +inter2-orig whose MSG capped: per cap [axe regs single
                            sure fix result others]: what sure.intr, the level's fix, the level's
                            result and each OTHER step's MSG have at the capped axe
                            (%none %this %split, %above: a %this above it)
  [%x18n bn]                an +inter2-orig result (any level) with bn > 0 %both nodes with a %none part
  [%x18k forks bn sh]       every +shape-collapse: forks in the lazy need, bn of the result, the
                            result when bn > 0 and small
  [%x18f mug]               `finish` of +compile-scc-in, before +coerce-lazy
  [%x18d path up tgt]       a hit of a NEW path of the patched sure-loop (a crash of the unpatched
                            compiler): path %none (a %none part under a target that is not %none;
                            `up` whether a whole register is above) or %cell (a cell need against
                            a %this / %both target); tgt the target when small

Corpora (2026-12-06, outputs summarized by capmeetsum.py in capmeet.txt):
  the W14 witness: coord/covfix/covrun.hoon (formalization-keep scratch), runhoon.sh
  the registered corpus: regport.py --plain OUT --set <regsmall,soft,mean,order> --lib OUT.hoon --clear,
      heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/test.hoon 1500 (about 40 s)
  hoon.hoon gates: the same with --set jam,cue,mink,scot,ream (about 50 s)
  real code: a desk COPY with OUT.hoon as lib/nock-compilation.hoon, pillarms/steelgen.sh PILL DESK,
      heavy.sh 6G capmeetbench.sh {mint,ream,nuck} 1 PILL LOG (35 s, 31 s, 3 s first run)
"""
import sys

HELPERS = r'''::  track X18 (TEST ONLY): instrumentation helpers
::
+$  x18-k  ?(%none %this %split %above)
+$  x18-sh  $@(?(%n %t) $^([x18-sh x18-sh] [%b x18-sh x18-sh]))
++  x18-show
  |=  n=need-ordered
  ^-  x18-sh
  ?-  -.n
    %none  %n
    %this  %t
    %both  [%b $(n h.n) $(n t.n)]
    ^      [$(n -.n) $(n +.n)]
  ==
++  x18-small
  |=  n=need-ordered
  ^-  (each x18-sh @ud)
  =/  r  (x18-regs n)
  ?:  (lte r 24)  [%& (x18-show n)]
  [%| r]
++  x18-regs
  |=  n=need-ordered
  ^-  @ud
  (need-ord-regs n 1.000.000.000)
::  every split node of .n lies under a cell of .less
::
++  x18-cel
  |=  [n=need-ordered less=cape]
  ^-  ?
  ?-  -.n
    %none  &
    %this  &
    %both  ?&(?=(^ less) $(n h.n, less -.less) $(n t.n, less +.less))
    ^      ?&(?=(^ less) $(n -.n, less -.less) $(n +.n, less +.less))
  ==
::  %both nodes with a %none part
::
++  x18-bn
  |=  n=need-ordered
  ^-  @ud
  ?-  -.n
    %none  0
    %this  0
    %both  ;:  add
             ?:(|(?=(%none -.h.n) ?=(%none -.t.n)) 1 0)
             $(n h.n)
             $(n t.n)
           ==
    ^      (add $(n -.n) $(n +.n))
  ==
::  the part of .n at .axe (a part under %this is %this, under %none %none)
::
++  x18-sub
  |=  [n=need-ordered axe=@]
  ^-  need-ordered
  ?:  =(1 axe)  n
  ?-  -.n
    %none  none+~
    %this  this+~
    %both  ?:(=(2 (cap axe)) $(n h.n, axe (mas axe)) $(n t.n, axe (mas axe)))
    ^      ?:(=(2 (cap axe)) $(n -.n, axe (mas axe)) $(n +.n, axe (mas axe)))
  ==
::  what .n has at .axe: %above when a %this is above it
::
++  x18-at
  |=  [n=need-ordered axe=@]
  ^-  ?(%none %this %split %above)
  ?:  =(1 axe)
    ?-  -.n
      %none  %none
      %this  %this
      %both  %split
      ^      %split
    ==
  ?-  -.n
    %none  %none
    %this  %above
    %both  ?:(=(2 (cap axe)) $(n h.n, axe (mas axe)) $(n t.n, axe (mas axe)))
    ^      ?:(=(2 (cap axe)) $(n -.n, axe (mas axe)) $(n +.n, axe (mas axe)))
  ==
::  forks in a lazy need
::
++  x18-nforks
  |=  laz=need-lazy
  ^-  @ud
  =/  f  fork.laz
  =/  b  bond.laz
  =/  acc=@ud  0
  |-  ^-  @ud
  ?^  f  $(f t.f, acc :(add acc 1 (x18-nforks laz.y.i.f) (x18-nforks laz.n.i.f)))
  ?^  b  $(b t.b, acc (add acc (x18-nforks laz.i.b)))
  acc
::  where +uni-need-ord of .a and .b meets a %this with a cell or a %both
::  (its recursion, mirrored)
::
++  x18-meets
  |=  [a=need-ordered b=need-ordered]
  ^-  (list [axe=@ side=?(%a %b) kind=?(%cell %both)])
  =/  axe=@  1
  |-  ^-  (list [axe=@ side=?(%a %b) kind=?(%cell %both)])
  ?:  =(a b)  ~
  ?:  ?=(%none -.a)  ~
  ?:  ?=(%none -.b)  ~
  ?:  ?=(%this -.a)
    ?:  ?=(%both -.b)  [axe %a %both]~
    [axe %a %cell]~
  ?:  ?=(%this -.b)
    ?:  ?=(%both -.a)  [axe %b %both]~
    [axe %b %cell]~
  =/  [h-a=need-ordered t-a=need-ordered]
    ?:  ?=(%both -.a)  [h t]:a
    ?>  ?=(^ -.a)
    a
  =/  [h-b=need-ordered t-b=need-ordered]
    ?:  ?=(%both -.b)  [h t]:b
    ?>  ?=(^ -.b)
    b
  (weld $(a h-a, b h-b, axe (peg axe 2)) $(a t-a, b t-b, axe (peg axe 3)))
::
+$  x18-log  (list $%([%cap axe=@ regs=@ud single=?(%n %t)] [%unk axe=@ less=?] [%spl axe=@ regs=@ud]))
::  +msg-need-ord with the cap .max and a log of its caps, no memo
::
++  x18-msg
  |=  [a=need-ordered b=need-ordered less=cape max=@ud axe=@]
  ^-  [need-ordered x18-log]
  =*  msg  .
  ?:  =(a b)  [a ~]
  ?:  ?&  |(?=(%this -.a) ?=(%none -.a))
          |(?=(%this -.b) ?=(%none -.b))
      ==
    [this+~ ~]
  ?:  ?&  ?=(@ less)
          ?|  ?=(%this -.a)
              ?=(%none -.a)
              ?=(%this -.b)
              ?=(%none -.b)
      ==  ==
    [this+~ [%unk axe less]~]
  ?:  ?|  ?=(%this -.a)
          ?=(%none -.a)
          ?=(%this -.b)
          ?=(%none -.b)
      ==
    =/  [single=need-ordered double=need-ordered]
      ?:  |(?=(%this -.a) ?=(%none -.a))  [a b]
      [b a]
    ::
    =/  h-double
      ?:  ?=(%both -.double)  h.double
      ?>  ?=(^ -.double)
      -.double
    ::
    =/  t-double
      ?:  ?=(%both -.double)  t.double
      ?>  ?=(^ -.double)
      +.double
    ::
    =/  l  (msg none+~ h-double -.less max (peg axe 2))
    =/  r  (msg none+~ t-double +.less max (peg axe 3))
    =/  res=need-ordered
      ?:  |(?=(%this -.single) ?=(%both -.double))  [%both -.l -.r]
      %-  cons-need
      [-.l -.r]
    =/  log  (weld +.l +.r)
    =/  n  (need-ord-regs res max)
    ?:  (gth n max)
      [this+~ [[%cap axe (x18-regs res) ?:(?=(%this -.single) %t %n)] log]]
    [res [[%spl axe n] log]]
  ::
  =/  two
    |=  [k=? l=[need-ordered x18-log] r=[need-ordered x18-log]]
    ^-  [need-ordered x18-log]
    :_  (weld +.l +.r)
    ?:  k  [%both -.l -.r]
    (cons-need -.l -.r)
  ?:  ?=(%both -.a)
    ?:  ?=(%both -.b)
      %^  two  &
        (msg h.a h.b (hed:ca less) max (peg axe 2))
      (msg t.a t.b (tel:ca less) max (peg axe 3))
    %^  two  &
      (msg h.a p.b (hed:ca less) max (peg axe 2))
    (msg t.a q.b (tel:ca less) max (peg axe 3))
  ?:  ?=(%both -.b)
    %^  two  &
      (msg p.a h.b (hed:ca less) max (peg axe 2))
    (msg q.a t.b (tel:ca less) max (peg axe 3))
  %^  two  |
    (msg p.a p.b (hed:ca less) max (peg axe 2))
  (msg q.a q.b (tel:ca less) max (peg axe 3))
::  +msg-need-ord-fix-aware with the cap .max and the log, no memo
::
++  x18-fixa
  |=  [a=need-ordered b=need-ordered fix=need-ordered less=cape max=@ud axe=@]
  ^-  [need-ordered x18-log]
  =*  msg  .
  ?:  =(a b)  [a ~]
  ?:  |(?=(%this -.fix) ?=(%none -.fix))
    (x18-msg a b less max axe)
  ?:  &(?=(%none -.a) =(b fix))  [b ~]
  ?:  &(?=(%none -.b) =(a fix))  [a ~]
  =/  need-here=?  |(?=(%this -.a) ?=(%this -.b) ?=(%both -.a) ?=(%both -.b))
  =/  l
    (msg (hed-need-ord a) (hed-need-ord b) (hed-need-ord fix) (hed:ca less) max (peg axe 2))
  =/  r
    (msg (tel-need-ord a) (tel-need-ord b) (tel-need-ord fix) (tel:ca less) max (peg axe 3))
  =/  x  (cons-need -.l -.r)
  :_  (weld +.l +.r)
  ?-  -.x
    %none  ?:(need-here [%this ~] [%none ~])
    ^      ?:(need-here [%both x] x)
  ==
::  +inter2-orig with the cap .max: the result and, at the top level, the
::  accumulator before each step and the step's MSG
::
++  x18-steps
  |=  [intr=need-inter2 fix=need-inter2 less=cape max=@ud]
  ^-  [acc=need-ordered steps=(list [acc=need-ordered msg=need-ordered])]
  =/  acc=need-ordered  sure.intr
  =/  forks  fork.intr
  =/  fixes  fork.fix
  =|  steps=(list [acc=need-ordered msg=need-ordered])
  |-  ^-  [acc=need-ordered steps=(list [acc=need-ordered msg=need-ordered])]
  ?~  forks  [acc (flop steps)]
  ?>  ?=(^ fixes)
  =/  o-y  acc:(x18-steps y.i.forks y.i.fixes less max)
  =/  o-n  acc:(x18-steps n.i.forks n.i.fixes less max)
  =/  m  -:(x18-fixa o-y o-n sure.fix less max 1)
  $(acc (uni-need-ord acc m), steps [[acc m] steps], forks t.forks, fixes t.fixes)
::  the print of the caps of a step of +inter2-orig: what the other
::  contributors of the join have at each capped axis
::
++  x18-cap-print
  |=  [intr=need-inter2 fix=need-inter2 less=cape i=@ud log=x18-log]
  ^-  ?
  =/  t6  (x18-steps intr fix less split-max)
  =/  ms  (turn steps.t6 |=([acc=need-ordered msg=need-ordered] msg))
  =/  rows
    %+  murn  log
    |=  e=$%([%cap axe=@ regs=@ud single=?(%n %t)] [%unk axe=@ less=?] [%spl axe=@ regs=@ud])
    ?.  ?=(%cap -.e)  ~
    =/  j=@ud  0
    =|  oth=(list x18-k)
    =/  l  ms
    |-  ^-  (unit [@ @ud ?(%n %t) x18-k x18-k x18-k (list x18-k)])
    ?^  l
      $(l t.l, j +(j), oth ?:(=(i j) oth [(x18-at i.l axe.e) oth]))
    :-  ~
    :*  axe.e  regs.e  single.e
        (x18-at sure.intr axe.e)
        (x18-at sure.fix axe.e)
        (x18-at acc.t6 axe.e)
        (flop oth)
    ==
  ~&  [%x18c i (lent ms) rows]
  &
::
::  the print of the meets of a step of +inter2-orig
::
++  x18-meet-print
  |=  $:  intr=need-inter2  fix=need-inter2  less=cape  i=@ud
          acc=need-ordered  msg=need-ordered  log=x18-log
          me=(list [axe=@ side=?(%a %b) kind=?(%cell %both)])
      ==
  ^-  ?
  =/  t6  (x18-steps intr fix less split-max)
  ~|  %x18-twin-differs
  ?>  =((snag i steps.t6) [acc msg])
  =/  tw  (x18-steps intr fix less (bex 64))
  =/  sw  (snag i steps.tw)
  =/  caps=(list @)
    %+  murn  log
    |=  e=$%([%cap axe=@ regs=@ud single=?(%n %t)] [%unk axe=@ less=?] [%spl axe=@ regs=@ud])
    ?.(?=(%cap -.e) ~ `axe.e)
  =/  rows
    %+  turn  me
    |=  [axe=@ side=?(%a %b) kind=?(%cell %both)]
    =/  other=need-ordered  (x18-sub ?:(?=(%a side) msg acc) axe)
    :*  axe  side  kind
        (x18-at ?:(?=(%a side) acc.sw msg.sw) axe)
        &(?=(%b side) ?=(^ (find ~[axe] caps)))
        (x18-bn (uni-need-ord this+~ other))
        (x18-regs other)
    ==
  ~&  [%x18b i (lent steps.tw) rows (x18-small acc) (x18-small msg)]
  &
::
'''

A_SPLIT = '''++  split-max  6
'''

A_CAP = '''    ?:  (gth (need-ord-regs res split-max) split-max)  this+~
    res
'''
P_CAP = '''    ?:  (gth (need-ord-regs res split-max) split-max)
      ~&  [%x18a (x18-regs res) ?:(?=(%this -.single) %t %n) (x18-cel res less)]
      this+~
    res
'''

A_ORIG = '''  =*  orig  .
  =/  acc=need-ordered  sure.intr
  =/  forks  fork.intr
  =/  fixes  fork.fix
  |-  ^-  need-ordered
  ?~  forks  acc
  ?>  ?=(^ fixes)
  =/  o-y  (orig y.i.forks y.i.fixes less)
  =/  o-n  (orig n.i.forks n.i.fixes less)
  =/  msg-special  (msg-need-ord-fix-aware o-y o-n sure.fix less)
  $(acc (uni-need-ord acc msg-special), forks t.forks, fixes t.fixes)
'''
P_ORIG = '''  =*  orig  .
  =/  acc=need-ordered  sure.intr
  =/  forks  fork.intr
  =/  fixes  fork.fix
  =|  x18i=@ud
  |-  ^-  need-ordered
  ?~  forks
    =/  bn  (x18-bn acc)
    ~?  (gth bn 0)  [%x18n bn]
    acc
  ?>  ?=(^ fixes)
  =/  o-y  (orig y.i.forks y.i.fixes less)
  =/  o-n  (orig n.i.forks n.i.fixes less)
  =/  msg-special  (msg-need-ord-fix-aware o-y o-n sure.fix less)
  =/  x18l  (x18-fixa o-y o-n sure.fix less split-max 1)
  ~|  %x18-fixa-differs
  ?>  =(-.x18l msg-special)
  ~?  ?=(^ +.x18l)  [%x18o x18i +.x18l]
  ?>  ?|  !(lien +.x18l |=(e=$%([%cap axe=@ regs=@ud single=?(%n %t)] [%unk axe=@ less=?] [%spl axe=@ regs=@ud]) ?=(%cap -.e)))
          (x18-cap-print intr fix less x18i +.x18l)
      ==
  =/  x18e  (x18-meets acc msg-special)
  ?>  ?|  ?=(~ x18e)
          (x18-meet-print intr fix less x18i acc msg-special +.x18l x18e)
      ==
  $(acc (uni-need-ord acc msg-special), forks t.forks, fixes t.fixes, x18i +(x18i))
'''

A_SHAPE = '''  |=  [laz=need-lazy less=cape]
  ^-  need-ordered
  (inter2-collapse (inter1-to-inter2 (lazy-to-inter1 laz) less) less)
::
++  inter2-collapse
'''
P_SHAPE = '''  |=  [laz=need-lazy less=cape]
  ^-  need-ordered
  =/  x18r  (inter2-collapse (inter1-to-inter2 (lazy-to-inter1 laz) less) less)
  =/  bn  (x18-bn x18r)
  ~&  [%x18k (x18-nforks laz) bn ?:(=(0 bn) [%| 0] (x18-small x18r))]
  x18r
::
++  inter2-collapse
'''

A_NONE = '''        ?:  ?=(%none -.ned-target)  gen
        ?>  ?=(^ up)
'''
P_NONE = '''        ?:  ?=(%none -.ned-target)  gen
        ~&  [%x18d %none ?=(^ up) (x18-small (need-to-ordered ned-target))]
        ?>  ?=(^ up)
'''
A_CELL = '''        ?@  -.ned-target  sure-loop(ned none+~)
'''
P_CELL = '''        ?@  -.ned-target
          ~&  [%x18d %cell ?=(^ up) (x18-small (need-to-ordered ned-target))]
          sure-loop(ned none+~)
'''

A_MEM = '''    =/  done=?  ?=(%done mode)
    ?>  ?=(^ less.b)
'''
P_MEM = '''    =/  done=?  ?=(%done mode)
    ?>  ?=(^ less.b)
    ~?  done
      =/  j  (jam fol.b)
      :^  %x18m  (mug b)  (~(get by call.cole.jets.long-ska) b)
      [(met 3 j) ?:((lte (met 3 j) 64) `fol.b ~)]
'''

A_FIN = '''      =.  gen  (~(coerce-lazy comp gen) ned-final o laz cape.less.b)
'''
P_FIN = '''      ~&  [%x18f (mug b)]
      =.  gen  (~(coerce-lazy comp gen) ned-final o laz cape.less.b)
'''

#  the unpatched library (desk/): the prints go right before its two crash points
U_NONE = '''          %none
        ?>  ?=(%none -.ned-target)
'''
UP_NONE = '''          %none
        ~?  !?=(%none -.ned-target)  [%x18d %none %.n (x18-small (need-to-ordered ned-target))]
        ?>  ?=(%none -.ned-target)
'''
U_CELL = '''        ?@  -.ned-target  !!
'''
UP_CELL = '''        ?@  -.ned-target
          ~&  [%x18d %cell %.n (x18-small (need-to-ordered ned-target))]
          !!
'''

PATCHES = [(A_SPLIT, HELPERS + A_SPLIT), (A_CAP, P_CAP), (A_ORIG, P_ORIG), (A_SHAPE, P_SHAPE),
           (A_MEM, P_MEM), (A_FIN, P_FIN)]

if __name__ == '__main__':
    src = open(sys.argv[1]).read()
    sure = [(A_NONE, P_NONE), (A_CELL, P_CELL)]
    if src.count(A_NONE) == 0:
        sure = [(U_NONE, UP_NONE), (U_CELL, UP_CELL)]
    for a, p in PATCHES + sure:
        assert src.count(a) == 1, (a[:60], src.count(a))
        src = src.replace(a, p)
    open(sys.argv[2], 'w').write(src)
