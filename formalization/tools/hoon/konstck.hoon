::  Track RN1 run 41 (the fifth Hoon round of 2026-12-22: +mean-konst takes the bell alone, the constant of a
::  deferred %mean is the product sock that +eval-finalized finds for the final code of the bell): the hand programs
::  of track FIN (run eighteen, fin/r18/round/drvR.hoon) as cases of the dump of sccreal.py --hint, each poked on
::  its subjects as known socks, in FIN's order, in one threaded state.  Every formula is [11 [%mean TRAP] 0 0].
::  stale: the arm copies axis 6 of the trap [f v g], v comes from the subject (the witness: the second subject got
::  the constant of the first).  const: the arm is [1 tank].  memo: the arm is a %memo call.  nest: the arm is a
::  direct %2 of a pure callee.  gain: the arm is [4 1 41] (the bake folds it).  kform: as stale, v is a constant of
::  the enclosing formula.  The loop is the loop of tools/hoon/epbck.hoon.
=/  g=*  [1 %leaf]
=/  f=*  [[2 [0 1] 0 7] 0 6]
=/  mn  |=(t=* `*`[11 [%mean t] 0 0])
=/  x=*  [2 [0 1] 1 [1 %leaf 101 0]]
=/  progs=(list [nam=@tas fol=* subs=(list *)])
  :~  [%stale (mn [[1 f] 0 1]) ~[[[65 0] g] [[66 0] g] [[65 0] g]]]
      [%const (mn [[1 [1 %leaf 99 0]] 0 1]) ~[1 2]]
      [%memo (mn [[1 [11 [%memo 1 0] 1 %leaf 100 0]] 0 1]) ~[1 2]]
      [%nest (mn [[1 [2 [0 1] 1 x]] 0 1]) ~[1 2]]
      [%gain (mn [[1 [4 1 41]] 0 1]) ~[1 2]]
      [%kform (mn [[1 f] [1 75 0] 0 1]) ~[g]]
  ==
=/  cases=(list [nam=@tas sok=sock fol=*])
  %-  zing
  %+  turn  progs
  |=  [nam=@tas fol=* subs=(list *)]
  =/  i=@  0
  |-  ^-  (list [nam=@tas sok=sock fol=*])
  ?~  subs  ~
  :-  [(cat 3 nam (add '0' i)) &+i.subs fol]
  $(subs t.subs, i +(i))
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
