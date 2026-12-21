::  Track RN1 run 37 (the Hoon round of 2026-12-21, `epb` of the `%mean` branch of +soft-emit): the witness of run 36
::  (a deferred %mean as a branch of a fork in front of a soft call, whose epilogue block gets the ops of
::  +collapse-lazy-atom in front of the %hme) and its kin as cases of the dump of sccreal.py --hint.  To be run on
::  the instrumented library with `bake-mode off=~`: with baking on the bake pass folds the fork away.
=/  big=*
  =/  i=@  0
  =/  acc=*  [[2 [1 0] [1 [1 0]]] [0 6]]
  |-  ^-  *
  ?:  =(i 30)  acc
  $(i +(i), acc [[0 6] acc])
=/  f2=*  [[0 7] [7 [big [0 6]] [0 3]]]
=/  c2  |=(pay=* `*`[2 [[1 f2] pay] [1 f2]])
=/  wit
  |=  bod=*
  ^-  *
  =/  men=*  [11 [%mean [[1 f2] [0 3]]] bod]
  [11 [%memo [1 0]] [7 [6 [3 [0 2]] [[0 2] [0 3]] men] (c2 [6 [1 0] [[0 2] [0 3]] [0 1]])]]
=/  cases=(list [nam=@tas sok=sock fol=*])
  :~  [%m0k &+[0 1] (wit [4 [0 2]])]
      [%m0u [| ~] (wit [4 [0 2]])]
      [%m1k &+[0 1] (wit [4 [0 3]])]
      [%m1u [| ~] (wit [4 [0 3]])]
      [%m2k &+[0 1] (wit [4 [4 [0 2]]])]
      [%m2u [| ~] (wit [4 [4 [0 2]]])]
      [%m3k &+[0 1] (wit [3 [0 2]])]
      [%m3u [| ~] (wit [3 [0 2]])]
      [%m4k &+[0 1] (wit [4 [1 5]])]
      [%m4u [| ~] (wit [4 [1 5]])]
      [%m5k &+[0 1] (wit [0 3])]
      [%m5u [| ~] (wit [0 3])]
      [%m6k &+[0 1] (wit [[0 3] [4 [0 2]]])]
      [%m6u [| ~] (wit [[0 3] [4 [0 2]]])]
      [%m7k &+[0 1] (wit [6 [3 [0 3]] [0 3] [4 [0 3]]])]
      [%m7u [| ~] (wit [6 [3 [0 3]] [0 3] [4 [0 3]]])]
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
