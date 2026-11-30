::  Track K (README Gaps 19 (h), 2026-11-30): the raw blocks of direct calls
::  WITH A MEMO KEY, for the memo-key case of the models `callLR` /
::  `callDMR` (`lemmas/Ska/CompRingCall.lean`, checks in
::  `CompMemoCheck.lean`, written by `tools/gen/ringcheck.py memo`).  Every
::  `~+` whose hint is safe and known becomes in +fol-loop the call
::  [%2 [%0 1] [%1 f] [~ b [~ k]]], k the hint's value: an atom key gives
::  %cam (and %csm in the pessimistic block of +compiled-mono), a cell key
::  (persistent memoization) %csm with the subject whole (b-ned this).
::  Per root, on an unknown subject [| 0]: ska-poke, then +compiled-mono and
::  +compiled-nary of the root; the nomm, the top's need, n-args and less,
::  the raw blocks; every nary.cache entry (bell, need, blocks).  The same
::  print format as ringdump.hoon.
::
=/  memo=@  %memo
=/  cases=(list [nam=@tas fol=*])
  :~  [%ma [11 [memo 1 0] [4 0 1]]]
      [%mn [4 [11 [memo 1 0] [4 0 1]]]]
      [%mc [[11 [memo 1 7] [4 0 1]] [0 1]]]
      [%mb [6 [5 [0 1] 1 5] [11 [memo 1 0] [0 1]] [1 0]]]
      [%mp [6 [11 [memo 1 0] [5 [0 1] [1 5]]] [1 7] [1 8]]]
      [%mt [11 [memo 1 0] [[4 0 2] [4 0 3]]]]
      [%mk [11 [memo 1 5 6] [4 0 1]]]
      [%mj [[0 1] [11 [memo 1 5 6] [4 0 1]]]]
      [%ms [11 [memo 1 5 6] [[4 0 2] [4 0 3]]]]
      [%mu [4 [11 [memo 1 5 6] [[4 0 2] [4 0 3]]]]]
  ==
=/  dump
  |=  [tag=@tas s=straight]
  =/  bl  (sort ~(tap by blocks.s) |=([a=[k=@ *] b=[k=@ *]] (lth k.a k.b)))
  ~&  [tag %need need.s %nargs n-args.s]
  ~&  [tag %rawneed `*`need.s]
  |-  ^-  @
  ?~  bl  0
  ~&  [tag %raw `*`i.bl]
  $(bl t.bl)
~&  [%cole-a ~(tap by call.cole.jets.long-ska.state)]
=/  cs  cases
=/  done-a=@
  |-  ^-  @
  ?~  cs  0
  =.  nary.cache.state  ~
  =.  mono.cache.state  ~
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[| 0] ?>(?=(^ fol.i.cs) fol.i.cs)] long-ska.state ~(key by jets-hot.state))
  =^  scc=(set bell)  sccs.cache.state
    (scc-of func calls.long-ska.state sccs.cache.state)
  =^  raw=straight  cache.state  (compiled-mono func scc)
  =^  nar=straight  cache.state  (compiled-nary func scc)
  ~&  [nam.i.cs %func func]
  ~&  [nam.i.cs %nomm nomm:(~(got by code.long-ska.state) func)]
  ~&  [nam.i.cs %rawnomm `*`nomm:(~(got by code.long-ska.state) func) %rawless `*`less.func]
  ~&  [nam.i.cs %rawinl `*`(~(get by inl.cache.state) func)]
  =/  m  (dump (cat 3 nam.i.cs '-mono') raw)
  =/  n  (dump (cat 3 nam.i.cs '-nary') nar)
  =/  cal  ~(tap by nary.cache.state)
  =/  dd
    |-  ^-  @
    ?~  cal  0
    ?:  =(p.i.cal func)  $(cal t.cal)
    =/  cn  (~(get by code.long-ska.state) p.i.cal)
    ~&  [nam.i.cs %callee p.i.cal ?~(cn ~ `nomm.u.cn)]
    ~&  [nam.i.cs %rawcallee `*`p.i.cal `*`?~(cn ~ `nomm.u.cn)]
    ~&  [nam.i.cs %rawcalleeinl `*`(~(get by inl.cache.state) p.i.cal)]
    =/  k  (dump (cat 3 nam.i.cs '-callee') q.i.cal)
    $(cal t.cal)
  $(cs t.cs)
0
