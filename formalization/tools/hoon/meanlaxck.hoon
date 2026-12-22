::  Track RN1 run 40 (the Hoon round of 2026-12-22, the deferred %mean of +soft-emit: the goal's ops stay in the
::  epilogue block and the two copies hold the pop alone): the seven programs of track TOT (run twenty-three,
::  total/t23/mean/genm4.py) as cases of the dump of sccreal.py --hint.  A deferred %mean whose product meets a %lax
::  need, inside a %memo function whose subject is unknown, so the bake pass cannot fold the fork behind it: the
::  shape is reached under the DEFAULT bake mode.  Programs 2, 4, 5 and 7 have ops in front of the pop (the
::  witness is program 2); 1, 3 and 6 do not.  Each on the known subject [0 1] (k) and on an unknown one (u).
::  The loop is the loop of tools/hoon/epbck.hoon.
=/  big=*
  =/  i=@  0
  =/  acc=*  [[2 [1 0] [1 [1 0]]] [0 6]]
  |-  ^-  *
  ?:  =(i 30)  acc
  $(i +(i), acc [[0 6] acc])
=/  f2=*  [[0 7] [7 [big [0 6]] [0 3]]]
=/  c2  |=(pay=* `*`[2 [[1 f2] pay] [1 f2]])
=/  men=*  [11 [%mean [[1 f2] [0 3]]] [4 [0 2]]]
=/  rd=*  [6 [0 2] [[0 6] [0 7]] [0 3]]
=/  wit  |=(bod=* `*`[11 [%memo [1 0]] bod])
=/  progs=(list [nam=@tas fol=*])
  :~  [%w1 (wit [7 [[0 2] men] rd])]
      [%w2 (wit [7 [[0 2] [6 [3 [0 3]] [0 3] men]] rd])]
      [%w3 (wit [7 [[0 2] men] (c2 rd)])]
      [%w4 (wit [7 [[0 2] [6 [3 [0 2]] [[0 2] [0 3]] men]] (c2 rd)])]
      [%w5 (wit [7 [[0 2] [6 [3 [0 3]] [0 3] men]] (c2 rd)])]
      [%w6 (wit [7 [[0 3] men] rd])]
      [%w7 (wit [7 [[0 3] [6 [3 [0 2]] [0 2] men]] (c2 rd)])]
  ==
=/  cases=(list [nam=@tas sok=sock fol=*])
  %-  zing
  %+  turn  progs
  |=  [nam=@tas fol=*]
  :~  [(cat 3 nam %k) &+[0 1] fol]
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
