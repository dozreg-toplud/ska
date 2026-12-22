::  Track RN1 run 40 (the second Hoon round of 2026-12-22: +safe-fol-fol answers | for [%0 0], a crash is no safe
::  formula part): the hand programs of track FIN (run fourteen, fin/r14/hoon/drv_q1.hoon, drv_q2.hoon, drv_q3.hoon,
::  drv_q5.hoon) as cases of the dump of sccreal.py --hint.  A direct call whose formula part is a %6 with the
::  crash [%0 0] as a branch (the witness is w3: +mink crashes, the compiled code of the library before the round
::  returned 7), other crash branches (a), a recursive callee (b), a constant test (c), the product of the call not
::  used (d: the drop branch of +run), the call in a loop (e).  Each on the known subject [[0 0] 7] (k) and on an
::  unknown one (u).  The loop is the loop of tools/hoon/epbck.hoon.
=/  f=*  [0 3]
=/  g=*  [2 [0 1] 6 [0 2] [1 0 3] 0 0]
=/  c1=*  [2 [[3 0 2] [0 3]] [1 g]]
=/  c2=*  [2 [[1 1] [0 3]] [1 g]]
=/  c0=*  [2 [[1 0] [0 3]] [1 g]]
=/  mk  |=(d=* `*`[2 [0 1] 6 [0 2] [1 f] d])
=/  cl  |=(g=* `*`[2 [[1 1] [0 3]] [1 g]])
=/  fl=*  [6 [3 0 3] [2 [[0 2] [0 7]] [0 2]] [0 3]]
=/  gb=*  [2 [[1 fl] [0 3]] 6 [0 2] [1 fl] 0 0]
=/  big=*
  =/  i=@  0
  =/  acc=*  [1 0]
  |-  ^-  *
  ?:  =(i 26)  [[2 [1 0] [1 [1 0]]] acc]
  $(i +(i), acc [[1 0] acc])
=/  fp=*  [7 [big [0 1]] [0 3]]
=/  fq=*  [7 [[1 0] [0 1]] big]
=/  gd  |=(c=* `*`[7 [2 [0 1] 6 [0 2] [1 c] 0 0] [1 5]])
=/  lp=*
  :*  6  [3 [0 7]]
      [2 [[0 2] [[0 6] [0 15]]] [0 2]]
      [2 [[1 fl] [0 7]] 6 [0 6] [1 fl] 0 0]
  ==
=/  wide=*
  =/  i=@  0
  =/  acc=*  [0 1]
  |-  ^-  *
  ?:  =(i 30)  acc
  $(i +(i), acc [[0 1] acc])
=/  progs=(list [nam=@tas fol=*])
  :~  [%w1 [c1 c2]]
      [%w2 [c2 c1]]
      [%w3 c2]
      [%w4 c1]
      [%w5 [c0 c2]]
      [%w6 [c1 c1]]
      [%w7 [7 c1 c2]]
      [%w8 [[c1 c2] c1]]
      [%a1 (cl (mk [0 6]))]
      [%a2 (cl (mk [[0 0] 1 9]))]
      [%a3 (cl (mk [11 %hunk 0 0]))]
      [%a4 (cl (mk [11 [%spot 1 0] 0 0]))]
      [%a5 (cl (mk [[1 9] 0 0]))]
      [%b1 (cl gb)]
      [%b2 [(cl gb) [1 0]]]
      [%b3 [7 (cl gb) [1 5]]]
      [%b4 (cl [[2 [[1 fl] [0 3]] 6 [0 2] [1 fl] 0 0] [1 0]])]
      [%b5 (cl [7 [2 [[1 fl] [0 3]] 6 [0 2] [1 fl] 0 0] [1 5]])]
      [%c1 [2 [0 1] 6 [1 1] [1 f] 0 0]]
      [%c2 [2 [0 1] [0 0]]]
      [%c3 [2 [0 1] [[0 0] 1 9]]]
      [%d1 (cl (gd fp))]
      [%d2 (cl (gd fq))]
      [%d3 (cl (gd [0 3]))]
      [%d4 (cl (gd [1 9]))]
      [%e1 [2 [[1 lp] [[1 1] [0 3]]] [1 lp]]]
      [%e2 [[2 [[1 lp] [[1 1] [0 3]]] [1 lp]] [1 0]]]
      [%d5 (cl [7 [2 [0 1] 6 [0 2] [1 wide] 0 0] [1 5]])]
      [%d6 (cl [2 [0 1] 6 [0 2] [1 wide] 0 0])]
      [%d7 (cl [7 [2 [0 1] 6 [0 3] [1 wide] 0 0] [1 5]])]
  ==
=/  cases=(list [nam=@tas sok=sock fol=*])
  %-  zing
  %+  turn  progs
  |=  [nam=@tas fol=*]
  :~  [(cat 3 nam %k) &+[[0 0] 7] fol]
      [(cat 3 nam %u) [| ~] fol]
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
