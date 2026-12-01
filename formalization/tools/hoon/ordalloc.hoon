:: ordalloc.hoon (track T3, 2026-12-01, README Gaps 34): the cache invariant
:: under leaf (c) of MonoRunTotalOn (lemmas/Glue/Answers17.lean).
:: +need-ord-alloc-regs has two asserts (?<): a cell or a %both of the
:: ordered need whose two parts are both [%none ~] crashes.  The needs the
:: whole-subject run hands it come from +callee-need: with jets-hot ~ the
:: need of an entry of nary.cache (map-local of the mono compile is the
:: finished n-ary map, and a callee outside the SCC is read from nary.cache
:: or compiled into it).  So: after every %full poke, and after the %dire
:: pokes (mono and n-ary, at every key of code), EVERY need in nary.cache
:: passes the two asserts (`ok`), and every need in mono.cache too.
:: The cases are those of answers.hoon (same switches), with 33 more leaves:
:: direct calls of callees that read only parts of their subject (a head, a
:: tail's tail, two parts, a part in one branch only, nothing, through %7,
:: %10, %3, a nested call, hints, %12, recursive ones), and gates whose
:: samples are read in part.  Per run: [%needs n] the needs checked,
:: [%parts k] those with a [%none ~] part somewhere under a cell (so the
:: check is not empty), [%bad ..] and exit 1 at the first need that fails.
::
=/  from=@ud  0
=/  skip=(list @ud)  ~
=/  deep=?  |
=/  keep=@ud  1
=/  wipe=?  |
=/  ring=?  |
=/  ma=*  [6 [3 [0 3]] [9 5 [10 [3 [0 7]] [0 1]]] [1 0]]
=/  mb=*  [6 [3 [0 3]] [9 4 [10 [3 [0 7]] [0 1]]] [1 1]]
=/  cor=*  [[ma mb] [1 2 3 4 5 6 0]]
=/  dec=*
  [8 [1 0] [8 [1 [6 [5 [4 [0 6]] [0 7]] [0 6] [9 2 [10 [6 [4 [0 6]]] [0 1]]]]] [9 2 [0 1]]]]
=/  gat=*  [8 [1 [[4 [0 6]] 0 0]] [9 2 [10 [6 [0 3]] [0 2]]]]
=/  unk=*  [4 [0 1]]
=/  ls=(list *)
  ?:  ring
    :~  [9 4 [0 1]]
        [9 5 [0 1]]
        [[9 4 [0 1]] [9 5 [0 1]]]
        [9 4 [10 [3 unk] [0 1]]]
        [9 4 [10 [6 unk] [0 1]]]
    ==
  :~  [0 1]
      [0 2]
      [0 3]
      [0 6]
      [0 0]
      [1 0]
      [1 1]
      [1 5]
      [1 [2 3]]
      unk
      [3 [0 1]]
      [3 unk]
      [5 [0 2] [0 3]]
      [5 unk [1 0]]
      [[0 1] [0 1]]
      [unk [1 7]]
      [[0 3] [0 2]]
      [10 [2 [1 5]] [0 1]]
      [10 [0 [0 1]] [0 1]]
      [10 [1 unk] [0 1]]
      [11 %foo [0 1]]
      [11 [%bout [1 0]] unk]
      [11 [%memo [1 0]] unk]
      [11 [%memo [0 1]] unk]
      [11 [%mean [1 %x]] unk]
      [11 [%spot [1 0]] unk]
      [11 [%fast [1 0]] [0 1]]
      [12 [1 0] [0 1]]
      [2 [0 1] [1 unk]]
      [2 [0 1] [0 2]]
      [2 [0 1] [[1 0] unk]]
      [2 [0 1] unk]
      [6 [3 unk] [0 1] [[0 1] [0 1]]]
      [6 [3 unk] [1 0] unk]
      [6 [1 0] [0 1] [0 0]]
      [6 [1 2] [0 1] [0 1]]
      [6 unk [0 1] [0 1]]
      [7 [[0 1] unk] [0 3]]
      [8 unk [[0 2] [0 3]]]
      dec
      gat
      [2 [[0 1] [0 1]] [1 [0 2]]]
      [2 [[0 1] [0 1]] [1 [0 3]]]
      [2 [[0 1] [[0 1] unk]] [1 [0 6]]]
      [2 [[0 1] [[0 1] unk]] [1 [0 7]]]
      [2 [[0 1] [[0 1] unk]] [1 [[0 2] [0 7]]]]
      [2 [[0 1] [[0 1] unk]] [1 [4 [0 7]]]]
      [2 [[0 1] [[0 1] unk]] [1 [[0 1] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [[0 3] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [6 [3 [0 2]] [0 6] [0 7]]]]
      [2 [[0 1] [[0 1] unk]] [1 [6 [3 [0 6]] [0 2] [1 0]]]]
      [2 [[0 1] [[0 1] unk]] [1 [5 [0 6] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [1 0]]]
      [2 [[0 1] [[0 1] unk]] [1 [0 0]]]
      [2 [[0 1] [[0 1] unk]] [1 [7 [0 3] [0 2]]]]
      [2 [[0 1] [[0 1] unk]] [1 [7 [0 3] [[0 3] [0 3]]]]]
      [2 [[0 1] [[0 1] unk]] [1 [10 [2 [0 7]] [0 3]]]]
      [2 [[0 1] [[0 1] unk]] [1 [10 [6 [1 0]] [0 1]]]]
      [2 [[0 1] [[0 1] unk]] [1 [3 [0 3]]]]
      [2 [[0 1] [[0 1] unk]] [1 [[3 [0 3]] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [2 [[0 6] [0 7]] [1 [0 3]]]]]
      [2 [[0 1] [[0 1] unk]] [1 [2 [[0 6] [0 7]] [1 [[0 1] [0 2]]]]]]
      [2 [[0 1] [[0 1] unk]] [1 [11 [%memo [1 0]] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [11 [%bout [0 7]] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [11 [%mean [0 7]] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [12 [0 6] [0 7]]]]
      [2 [[0 1] [[0 1] unk]] [1 [6 [3 [0 3]] [9 2 [10 [3 [0 7]] [0 1]]] [0 6]]]]
      [2 [[0 1] [[0 1] unk]] [1 [6 [3 [0 6]] [2 [[0 2] [0 7] [0 6]] [0 2]] [0 7]]]]
      [8 [1 [[0 6] 0 0]] [9 2 [10 [6 [[0 3] [0 3]]] [0 2]]]]
      [8 [1 [[0 13] 0 0]] [9 2 [10 [6 [[0 3] [0 3]]] [0 2]]]]
      [8 [1 [[[0 12] [0 13]] 0 0]] [9 2 [10 [6 [[0 3] unk]] [0 2]]]]
      [8 [1 [[6 [3 [0 12]] [0 13] [0 6]] 0 0]] [9 2 [10 [6 [[0 3] unk]] [0 2]]]]
      [8 [1 [[6 [3 [0 12]] [9 2 [10 [6 [0 13]] [0 1]]] [0 13]] 0 0]] [9 2 [10 [6 [[0 3] [0 3]]] [0 2]]]]
      [8 [1 [[6 [3 [0 12]] [9 2 [10 [6 [[0 13] [0 12]]] [0 1]]] [0 13]] 0 0]] [9 2 [10 [6 [[0 3] [0 3]]] [0 2]]]]
  ==
=/  us=(list $-(* *))
  :~  |=(x=* x)
      |=(x=* [4 x])
      |=(x=* [3 x])
      |=(x=* [x [0 1]])
      |=(x=* [[0 1] x])
      |=(x=* [x x])
      |=(x=* [5 x [1 0]])
      |=(x=* [5 x x])
      |=(x=* [6 [3 x] [1 0] [1 1]])
      |=(x=* [6 x [1 0] [1 1]])
      |=(x=* [6 [3 unk] x [1 0]])
      |=(x=* [6 [3 unk] x x])
      |=(x=* [6 [3 unk] x [0 0]])
      |=(x=* [6 [5 x [1 0]] x [[0 1] x]])
      |=(x=* [7 x [0 1]])
      |=(x=* [7 x [0 2]])
      |=(x=* [7 x [0 3]])
      |=(x=* [7 x unk])
      |=(x=* [7 x [1 0]])
      |=(x=* [7 [0 1] x])
      |=(x=* [7 [[0 1] unk] x])
      |=(x=* [8 x [0 2]])
      |=(x=* [8 x [0 3]])
      |=(x=* [8 x [[0 2] [0 3]]])
      |=(x=* [8 x [4 [0 2]]])
      |=(x=* [10 [1 x] [0 1]])
      |=(x=* [10 [2 x] [[0 1] [0 1]]])
      |=(x=* [10 [3 [0 1]] x])
      |=(x=* [10 [0 x] [0 1]])
      |=(x=* [2 [0 1] [1 x]])
      |=(x=* [2 x [1 [0 1]]])
      |=(x=* [2 x [1 unk]])
      |=(x=* [2 [[0 1] x] [1 [4 [0 3]]]])
      |=(x=* [2 [[0 1] x] [1 [[0 2] [0 3]]]])
      |=(x=* [2 [0 1] x])
      |=(x=* [11 %foo x])
      |=(x=* [11 [%bout [1 0]] x])
      |=(x=* [11 [%bout x] [0 1]])
      |=(x=* [11 [%memo [1 0]] x])
      |=(x=* [11 [%memo [1 [5 6]]] x])
      |=(x=* [11 [%mean x] [0 1]])
      |=(x=* [11 [%mean [1 0]] x])
      |=(x=* [11 [%mean [1 x]] unk])
      |=(x=* [11 [%spot [1 0]] x])
      |=(x=* [12 [1 0] x])
      |=(x=* [12 x [0 1]])
  ==
=/  vs=(list $-(* *))
  :~  |=(x=* [4 x])
      |=(x=* [[0 1] x])
      |=(x=* [6 [3 unk] x [1 0]])
      |=(x=* [6 [3 x] [0 1] x])
      |=(x=* [7 x [0 3]])
      |=(x=* [8 x [[0 2] [0 3]]])
      |=(x=* [2 [[0 1] x] [1 [[0 2] [0 3]]]])
      |=(x=* [11 [%memo [1 0]] x])
      |=(x=* [11 [%mean [1 0]] x])
      |=(x=* [11 [%bout [1 0]] x])
  ==
=/  one=(list *)
  %-  zing
  %+  turn  ls
  |=  l=*
  (turn us |=(u=$-(* *) (u l)))
=/  fols=(list *)
  ?.  deep  one
  %-  zing
  %+  turn  one
  |=  f=*
  (turn vs |=(v=$-(* *) (v f)))
=/  subs=(list *)  ?:(ring ~[cor] ~[0 [1 2] [[1 2] 3 4]])
=/  cases=(list [sub=* fol=*])
  %-  zing
  %+  turn  fols
  |=  f=*
  (turn subs |=(s=* [s f]))
~&  [%cases (lent cases)]
=?  ..poke  ring  +:(poke [%fast | ~[[/mm [& cor]]]])
=/  start  ..poke
=/  non  |=(x=* ?&(?=(^ x) =(%none -.x)))
=/  ok
  |=  o=*
  ^-  ?
  ?@  o  |
  ?:  =(%none -.o)  &
  ?:  =(%this -.o)  &
  =/  ht=*  ?:(=(%both -.o) +.o o)
  ?@  ht  |
  ?&  !&((non -.ht) (non +.ht))
      $(o -.ht)
      $(o +.ht)
  ==
=/  prt
  |=  o=*
  ^-  ?
  ?@  o  |
  ?:  =(%none -.o)  |
  ?:  =(%this -.o)  |
  =/  ht=*  ?:(=(%both -.o) +.o o)
  ?@  ht  |
  ?|((non -.ht) (non +.ht) $(o -.ht) $(o +.ht))
=/  n=@ud  0
=/  needs=@ud  0
=/  parts=@ud  0
=/  dires=@ud  0
|-  ^-  @
?~  cases  ~&([%done %cases n %dires dires %needs needs %parts parts] 0)
?:  |((lth n from) ?=(^ (find ~[n] skip)))
  $(cases t.cases, n +(n))
=?  ..poke  =(0 (mod n keep))  start
=^  p  ..poke  (poke [%full sub.i.cases fol.i.cases])
=/  chk
  |=  [nar=(list [bell straight]) mon=(list [bell straight])]
  ^-  [@ud @ud]
  =/  all=(list *)
    (weld (turn nar |=([b=bell s=straight] need.s)) (turn mon |=([b=bell s=straight] need.s)))
  =/  bad=(list *)  (skim all |=(x=* !(ok x)))
  ?^  bad  ~&  [%bad n sub.i.cases fol.i.cases i.bad]  !!
  [(lent all) (lent (skim all prt))]
=/  c1  (chk ~(tap by nary.cache.state) ~(tap by mono.cache.state))
?.  =(0 (mod +(n) keep))
  $(cases t.cases, n +(n), needs (add needs -.c1), parts (add parts +.c1))
=/  keys=(list bell)  ~(tap in ~(key by code.long-ska.state))
=/  i=@ud  0
=^  k=@ud  ..poke
  |-  ^-  [@ud _..poke]
  ?~  keys  [i ..poke]
  =?  nary.cache.state  wipe  ~
  =?  mono.cache.state  wipe  ~
  =?  inl.cache.state  wipe  ~
  =?  sure.cache.state  wipe  ~
  =^  q  ..poke  (poke [%dire i.keys &])
  =/  c2  (chk ~(tap by nary.cache.state) ~(tap by mono.cache.state))
  =?  nary.cache.state  wipe  ~
  =?  mono.cache.state  wipe  ~
  =?  inl.cache.state  wipe  ~
  =?  sure.cache.state  wipe  ~
  =^  r  ..poke  (poke [%dire i.keys |])
  =/  c3  (chk ~(tap by nary.cache.state) ~(tap by mono.cache.state))
  $(keys t.keys, i +(i))
=/  c4  (chk ~(tap by nary.cache.state) ~(tap by mono.cache.state))
%=  $
  cases  t.cases
  n      +(n)
  dires  (add dires (mul 2 k))
  needs  (add needs (add -.c1 -.c4))
  parts  (add parts (add +.c1 +.c4))
==
