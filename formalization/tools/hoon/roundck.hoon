::  Track RL2: the witnesses of the three changes of the Hoon round of 2026-12-20 as cases of the dump of sccreal.py --hint
=/  d=*  [[1 2] [3 4]]
=/  callee=*
  [7 [6 [0 2] [1 0] [11 %bout [7 [[4 [0 6]] [0 1]] [0 3]]]] [7 [[0 12] [6 [0 2] [0 6] [0 7]]] [0 3]]]
=/  root=*  [7 [[0 2] [[0 3] [1 d]]] [11 [%memo [1 0]] callee]]
=/  sub=*  [0 [5 6]]
=/  root-a=*  root
=/  sub-a=*  sub
=/  big=*
  =/  i=@  0
  =/  acc=*  [0 7]
  |-  ^-  *
  ?:  =(i 26)  [[2 [0 7] [1 [0 1]]] acc]
  $(i +(i), acc [[0 7] acc])
=/  seven=*  [7 [big [0 7]] [0 3]]
=/  f3=*  [[11 [%spot [1 9]] [0 12]] seven]
=/  c3  |=(pay=* `*`[2 [[1 f3] pay] [1 f3]])
=/  m=*
  :-  [0 2]
  :-  [6 [3 [0 6]] [(c3 [0 4]) [[[0 20] [0 21]] [[[0 22] [0 23]] [[0 41] [0 43]]]]] [1 0]]
  [6 [3 [0 7]] [[[0 17] [0 19]] [[[0 20] [0 21]] [[0 22] [0 23]]]] [1 0]]
=/  pr  |=(k=@ `*`[[1 k] [0 2]])
=/  p=*
  :-  [[(pr 100) (pr 101)] [(pr 102) (pr 103)]]
  [[(pr 104) (pr 105)] [(pr 106) (pr 107)]]
=/  root=*  [(c3 [0 3]) [7 [p [0 3]] [11 [%memo [1 0]] m]]]
=/  sub=*  [7 [[8 9] [10 11]]]
=/  root-b=*  root
=/  sub-b=*  sub
=/  big=*
  =/  i=@  0
  =/  acc=*  [0 6]
  |-  ^-  *
  ?:  =(i 26)  [[2 [0 6] [1 [0 1]]] acc]
  $(i +(i), acc [[0 6] acc])
=/  tst=*  [3 [7 [big [0 6]] [0 3]]]
=/  ga=*  [6 [3 [0 6]] [[0 28] [0 29]] [1 0]]
=/  gb=*  [6 tst [[0 28] [0 29]] [1 0]]
=/  ge=*  [6 tst [[0 12] [0 13]] [0 6]]
=/  gf=*  [7 [big [0 1]] [7 [0 3] ga]]
=/  gd=*  [6 [3 [0 6]] [[0 28] [0 29]] [7 [big [[0 29] [0 28]]] [0 3]]]
=/  gs=(list *)  ~[gb ge gf gd]
=/  p1=*  [6 [3 [0 2]] [0 2] [0 3]]
=/  p2=*  [6 [3 [0 2]] [0 3] [0 2]]
=/  p4=*  [[0 2] [6 [3 [0 6]] [0 6] [0 7]]]
=/  p5=*  [[6 [3 [0 2]] [0 2] [0 3]] [0 3]]
=/  ps=(list *)  ~[p1 p2 p4 p5]
=/  roots=(list *)
  %+  weld
    ^-  (list *)
    %-  zing
    %+  turn  gs
    |=  g=*
    %+  turn  ps
    |=  p=*
    `*`[2 [[1 g] p] [1 g]]
  ^-  (list *)
  %+  turn  ps
  |=  p=*
  `*`[7 [[1 ga] p] [11 [%memo [1 0]] ga]]
=/  roots-c2=(list *)  roots
=/  big=*
  =/  i=@  0
  =/  acc=*  [0 6]
  |-  ^-  *
  ?:  =(i 26)  [[2 [0 6] [1 [0 1]]] acc]
  $(i +(i), acc [[0 6] acc])
=/  tst=*  [3 [7 [big [0 6]] [0 3]]]
=/  ga=*  [6 [3 [0 6]] [[0 28] [0 29]] [1 0]]
=/  gb=*  [6 tst [[0 28] [0 29]] [1 0]]
=/  ge=*  [6 tst [[0 12] [0 13]] [0 6]]
=/  gf=*  [7 [big [0 1]] [7 [0 3] ga]]
=/  gd=*  [6 [3 [0 6]] [[0 28] [0 29]] [7 [big [[0 29] [0 28]]] [0 3]]]
=/  gh=*  [6 tst [[0 28] [0 29]] [6 [3 [0 14]] [[0 29] [0 28]] [1 0]]]
=/  gi=*  [6 tst [[0 28] [0 29]] [6 [3 [0 14]] [[0 29] [0 28]] [0 14]]]
=/  gj=*  [6 tst [6 [3 [0 14]] [[0 28] [0 29]] [1 1]] [6 [3 [0 14]] [[0 29] [0 28]] [1 0]]]
=/  gs=(list *)  ~[gh gi gj gd]
=/  p1=*  [6 [3 [0 2]] [0 2] [0 3]]
=/  p2=*  [6 [3 [0 2]] [0 3] [0 2]]
=/  p4=*  [[0 2] [6 [3 [0 6]] [0 6] [0 7]]]
=/  p5=*  [[6 [3 [0 2]] [0 2] [0 3]] [0 3]]
=/  ps=(list *)  ~[p1 p2 p4 p5]
=/  roots=(list *)
  %+  weld
    ^-  (list *)
    %-  zing
    %+  turn  gs
    |=  g=*
    %+  turn  ps
    |=  p=*
    `*`[2 [[1 g] p] [1 g]]
  ^-  (list *)
  %+  turn  ps
  |=  p=*
  `*`[7 [[1 ga] p] [11 [%memo [1 0]] ga]]
=/  roots-c4=(list *)  roots
=/  big30=*
  =/  i=@  0
  =/  acc=*  [0 30]
  |-  ^-  *
  ?:  =(i 26)  [[2 [0 30] [1 [0 1]]] acc]
  $(i +(i), acc [[0 30] acc])
=/  fk=*  [6 [3 [0 6]] [[0 12] [0 13]] [0 6]]
=/  gk=*  [7 [big30 [0 1]] [7 [0 3] fk]]
=/  gm=*  [6 [3 [0 6]] [7 [big30 [[0 12] [0 13]]] [0 3]] [7 [big30 [0 6]] [0 3]]]
=/  gn=*  [fk [7 [big30 [1 0]] [0 3]]]
=/  go=*  [7 [big30 [0 1]] [7 [0 3] [6 [3 [0 6]] [[0 13] [0 12]] [1 0]]]]
=/  gs=(list *)  ~[gk gm gn go]
=/  p1=*  [6 [3 [0 2]] [0 2] [0 3]]
=/  p2=*  [6 [3 [0 2]] [0 3] [0 2]]
=/  p4=*  [[0 2] [6 [3 [0 6]] [0 6] [0 7]]]
=/  p5=*  [[6 [3 [0 2]] [0 2] [0 3]] [0 3]]
=/  ps=(list *)  ~[p1 p2 p4 p5]
=/  roots=(list *)
  ^-  (list *)
  %-  zing
  %+  turn  gs
  |=  g=*
  %+  turn  ps
  |=  p=*
  `*`[2 [[1 g] p] [1 g]]
=/  roots-c5=(list *)  roots
=/  cases=(list [nam=@tas sok=sock fol=*])
  :~  [%a1 &+sub-a root-a]
      [%b1 &+sub-b root-b]
      [%c2k0 &+[[5 [7 9]] 0] (snag 0 roots-c2)]
      [%c2u0 [| ~] (snag 0 roots-c2)]
      [%c2k1 &+[[5 [7 9]] 0] (snag 1 roots-c2)]
      [%c2u1 [| ~] (snag 1 roots-c2)]
      [%c2k2 &+[[5 [7 9]] 0] (snag 2 roots-c2)]
      [%c2u2 [| ~] (snag 2 roots-c2)]
      [%c2k3 &+[[5 [7 9]] 0] (snag 3 roots-c2)]
      [%c2u3 [| ~] (snag 3 roots-c2)]
      [%c2k4 &+[[5 [7 9]] 0] (snag 4 roots-c2)]
      [%c2u4 [| ~] (snag 4 roots-c2)]
      [%c2k5 &+[[5 [7 9]] 0] (snag 5 roots-c2)]
      [%c2u5 [| ~] (snag 5 roots-c2)]
      [%c2k6 &+[[5 [7 9]] 0] (snag 6 roots-c2)]
      [%c2u6 [| ~] (snag 6 roots-c2)]
      [%c2k7 &+[[5 [7 9]] 0] (snag 7 roots-c2)]
      [%c2u7 [| ~] (snag 7 roots-c2)]
      [%c2k8 &+[[5 [7 9]] 0] (snag 8 roots-c2)]
      [%c2u8 [| ~] (snag 8 roots-c2)]
      [%c2k9 &+[[5 [7 9]] 0] (snag 9 roots-c2)]
      [%c2u9 [| ~] (snag 9 roots-c2)]
      [%c2k10 &+[[5 [7 9]] 0] (snag 10 roots-c2)]
      [%c2u10 [| ~] (snag 10 roots-c2)]
      [%c2k11 &+[[5 [7 9]] 0] (snag 11 roots-c2)]
      [%c2u11 [| ~] (snag 11 roots-c2)]
      [%c2k12 &+[[5 [7 9]] 0] (snag 12 roots-c2)]
      [%c2u12 [| ~] (snag 12 roots-c2)]
      [%c2k13 &+[[5 [7 9]] 0] (snag 13 roots-c2)]
      [%c2u13 [| ~] (snag 13 roots-c2)]
      [%c2k14 &+[[5 [7 9]] 0] (snag 14 roots-c2)]
      [%c2u14 [| ~] (snag 14 roots-c2)]
      [%c2k15 &+[[5 [7 9]] 0] (snag 15 roots-c2)]
      [%c2u15 [| ~] (snag 15 roots-c2)]
      [%c2k16 &+[[5 [7 9]] 0] (snag 16 roots-c2)]
      [%c2u16 [| ~] (snag 16 roots-c2)]
      [%c2k17 &+[[5 [7 9]] 0] (snag 17 roots-c2)]
      [%c2u17 [| ~] (snag 17 roots-c2)]
      [%c2k18 &+[[5 [7 9]] 0] (snag 18 roots-c2)]
      [%c2u18 [| ~] (snag 18 roots-c2)]
      [%c2k19 &+[[5 [7 9]] 0] (snag 19 roots-c2)]
      [%c2u19 [| ~] (snag 19 roots-c2)]
      [%c4k0 &+[[5 [7 9]] 0] (snag 0 roots-c4)]
      [%c4u0 [| ~] (snag 0 roots-c4)]
      [%c4k1 &+[[5 [7 9]] 0] (snag 1 roots-c4)]
      [%c4u1 [| ~] (snag 1 roots-c4)]
      [%c4k2 &+[[5 [7 9]] 0] (snag 2 roots-c4)]
      [%c4u2 [| ~] (snag 2 roots-c4)]
      [%c4k3 &+[[5 [7 9]] 0] (snag 3 roots-c4)]
      [%c4u3 [| ~] (snag 3 roots-c4)]
      [%c4k4 &+[[5 [7 9]] 0] (snag 4 roots-c4)]
      [%c4u4 [| ~] (snag 4 roots-c4)]
      [%c4k5 &+[[5 [7 9]] 0] (snag 5 roots-c4)]
      [%c4u5 [| ~] (snag 5 roots-c4)]
      [%c4k6 &+[[5 [7 9]] 0] (snag 6 roots-c4)]
      [%c4u6 [| ~] (snag 6 roots-c4)]
      [%c4k7 &+[[5 [7 9]] 0] (snag 7 roots-c4)]
      [%c4u7 [| ~] (snag 7 roots-c4)]
      [%c4k8 &+[[5 [7 9]] 0] (snag 8 roots-c4)]
      [%c4u8 [| ~] (snag 8 roots-c4)]
      [%c4k9 &+[[5 [7 9]] 0] (snag 9 roots-c4)]
      [%c4u9 [| ~] (snag 9 roots-c4)]
      [%c4k10 &+[[5 [7 9]] 0] (snag 10 roots-c4)]
      [%c4u10 [| ~] (snag 10 roots-c4)]
      [%c4k11 &+[[5 [7 9]] 0] (snag 11 roots-c4)]
      [%c4u11 [| ~] (snag 11 roots-c4)]
      [%c4k12 &+[[5 [7 9]] 0] (snag 12 roots-c4)]
      [%c4u12 [| ~] (snag 12 roots-c4)]
      [%c4k13 &+[[5 [7 9]] 0] (snag 13 roots-c4)]
      [%c4u13 [| ~] (snag 13 roots-c4)]
      [%c4k14 &+[[5 [7 9]] 0] (snag 14 roots-c4)]
      [%c4u14 [| ~] (snag 14 roots-c4)]
      [%c4k15 &+[[5 [7 9]] 0] (snag 15 roots-c4)]
      [%c4u15 [| ~] (snag 15 roots-c4)]
      [%c4k16 &+[[5 [7 9]] 0] (snag 16 roots-c4)]
      [%c4u16 [| ~] (snag 16 roots-c4)]
      [%c4k17 &+[[5 [7 9]] 0] (snag 17 roots-c4)]
      [%c4u17 [| ~] (snag 17 roots-c4)]
      [%c4k18 &+[[5 [7 9]] 0] (snag 18 roots-c4)]
      [%c4u18 [| ~] (snag 18 roots-c4)]
      [%c4k19 &+[[5 [7 9]] 0] (snag 19 roots-c4)]
      [%c4u19 [| ~] (snag 19 roots-c4)]
      [%c5k0 &+[[5 [7 9]] 0] (snag 0 roots-c5)]
      [%c5u0 [| ~] (snag 0 roots-c5)]
      [%c5k1 &+[[5 [7 9]] 0] (snag 1 roots-c5)]
      [%c5u1 [| ~] (snag 1 roots-c5)]
      [%c5k2 &+[[5 [7 9]] 0] (snag 2 roots-c5)]
      [%c5u2 [| ~] (snag 2 roots-c5)]
      [%c5k3 &+[[5 [7 9]] 0] (snag 3 roots-c5)]
      [%c5u3 [| ~] (snag 3 roots-c5)]
      [%c5k4 &+[[5 [7 9]] 0] (snag 4 roots-c5)]
      [%c5u4 [| ~] (snag 4 roots-c5)]
      [%c5k5 &+[[5 [7 9]] 0] (snag 5 roots-c5)]
      [%c5u5 [| ~] (snag 5 roots-c5)]
      [%c5k6 &+[[5 [7 9]] 0] (snag 6 roots-c5)]
      [%c5u6 [| ~] (snag 6 roots-c5)]
      [%c5k7 &+[[5 [7 9]] 0] (snag 7 roots-c5)]
      [%c5u7 [| ~] (snag 7 roots-c5)]
      [%c5k8 &+[[5 [7 9]] 0] (snag 8 roots-c5)]
      [%c5u8 [| ~] (snag 8 roots-c5)]
      [%c5k9 &+[[5 [7 9]] 0] (snag 9 roots-c5)]
      [%c5u9 [| ~] (snag 9 roots-c5)]
      [%c5k10 &+[[5 [7 9]] 0] (snag 10 roots-c5)]
      [%c5u10 [| ~] (snag 10 roots-c5)]
      [%c5k11 &+[[5 [7 9]] 0] (snag 11 roots-c5)]
      [%c5u11 [| ~] (snag 11 roots-c5)]
      [%c5k12 &+[[5 [7 9]] 0] (snag 12 roots-c5)]
      [%c5u12 [| ~] (snag 12 roots-c5)]
      [%c5k13 &+[[5 [7 9]] 0] (snag 13 roots-c5)]
      [%c5u13 [| ~] (snag 13 roots-c5)]
      [%c5k14 &+[[5 [7 9]] 0] (snag 14 roots-c5)]
      [%c5u14 [| ~] (snag 14 roots-c5)]
      [%c5k15 &+[[5 [7 9]] 0] (snag 15 roots-c5)]
      [%c5u15 [| ~] (snag 15 roots-c5)]
  ==
|-  ^-  @
?~  cases
  ~&  ^-  *
      :-  %code
      %+  turn  ~(tap by code.long-ska.state)
      |=([k=bell v=code-entry] [k nomm.v pure.v])
  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [sok.i.cases ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
~&  ^-  *
    :-  %oe
    %+  turn  ~(tap by nary.cache.state)
    |=([k=bell s=straight] [(mug k) need.s (~(get by sure.cache.state) k)])
$(cases t.cases)
