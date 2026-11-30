::  memoscc.hoon (track K9, README Gaps 19 (h), 2026-12-01): the two truth
::  risks of the record GateRest8 at memo-keyed calls.
::  (a) table: a DIRECT CALLEE of the root whose SCC has a member with a
::  memo-keyed call (every ~+ with a constant hint).  The root is
::  [7 [[1 R] [0 1]] [9 2 [0 1]]] on the unknown subject [| 0]: a direct call
::  of the arm R.  %sa: R = ~+ over [4 0 3] (one-bell SCC {R}, its call to the
::  body at the atom key 0).  %sb: R = ~+ over a loop that calls R again
::  (the SCC {R body}, R calls the member body at the atom key 0).  %sc: %sb
::  at the cell key [5 6] (R calls the member body at a cell key).
::  (b) callees: %sd, a root that calls its callee only at a cell key, and
::  %se, a root that calls the same callee at a cell key and at no key.
::  Per case after the poke's +scc-of, +compiled-mono and +compiled-nary:
::  every key of code with its nomm, whether nary / sure / sccs hold it
::  (and the size of its SCC), then the raw blocks of every nary entry.
::  Part B: +eval-top against .* on known subjects.  The gates take the
::  state as an argument (a gate defined before the pokes would read the
::  state of its own context, the fresh one).
::
=/  memo=@  %memo
=/  bb  [6 [5 [0 3] [1 5]] [1 5] [9 2 [10 [3 [4 0 3]] [0 1]]]]
=/  bc  [6 [5 [0 3] [1 6]] [1 6] [9 2 [10 [3 [4 0 3]] [0 1]]]]
=/  ra  [11 [memo 1 0] [4 0 3]]
=/  rb  [11 [memo 1 0] bb]
=/  rc  [11 [memo 1 5 6] bc]
=/  cases=(list [nam=@tas fol=*])
  :~  [%sa [7 [[1 ra] [0 1]] [9 2 [0 1]]]]
      [%sb [7 [[1 rb] [0 1]] [9 2 [0 1]]]]
      [%sc [7 [[1 rc] [0 1]] [9 2 [0 1]]]]
      [%sd [11 [memo 1 5 6] [4 4 4 4 4 0 1]]]
      [%se [[11 [memo 1 5 7] [4 4 4 4 4 4 0 1]] [2 [0 1] [1 [4 4 4 4 4 4 0 1]]]]]
  ==
=/  dump
  |=  [tag=* s=straight]
  =/  bl  (sort ~(tap by blocks.s) |=([a=[k=@ *] b=[k=@ *]] (lth k.a k.b)))
  ~&  [tag %need need.s %nargs n-args.s]
  |-  ^-  @
  ?~  bl  0
  ~&  [tag %raw `*`i.bl]
  $(bl t.bl)
=/  ents
  |=  [nam=@tas st=_state]
  =/  l  ~(tap by code.long-ska.st)
  |-  ^-  @
  ?~  l  0
  =/  sc  (~(get by sccs.cache.st) p.i.l)
  ~&  :*  nam  %code  fol.p.i.l  %nomm  `*`nomm.q.i.l
          %nary  (~(has by nary.cache.st) p.i.l)
          %sure  (~(get by sure.cache.st) p.i.l)
          %scc  ?~(sc ~ `~(wyt in u.sc))
      ==
  $(l t.l)
=/  nars
  |=  [nam=@tas st=_state]
  =/  l  ~(tap by nary.cache.st)
  |-  ^-  @
  ?~  l  0
  =/  d  (dump [nam fol.p.i.l] q.i.l)
  $(l t.l)
=/  cs  cases
=/  done-a=@
  |-  ^-  @
  ?~  cs  0
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[| 0] ?>(?=(^ fol.i.cs) fol.i.cs)] long-ska.state ~(key by jets-hot.state))
  ~&  [nam.i.cs %root %nomm `*`nomm:(~(got by code.long-ska.state) func)]
  =^  scc=(set bell)  sccs.cache.state
    (scc-of func calls.long-ska.state sccs.cache.state)
  =/  e0  (ents (cat 3 nam.i.cs '-scc') state)
  =^  raw=straight  cache.state  (compiled-mono func scc)
  =^  nar=straight  cache.state  (compiled-nary func scc)
  =/  e1  (ents (cat 3 nam.i.cs '-done') state)
  =/  m  (dump (cat 3 nam.i.cs '-mono') raw)
  =/  n  (nars nam.i.cs state)
  =.  nary.cache.state  ~
  =.  mono.cache.state  ~
  =.  sure.cache.state  ~
  =.  inl.cache.state  ~
  $(cs t.cs)
::  part B: the state is fresh again (part A ran inside its own trap)
=/  runs=(list [nam=@tas s=* fol=*])
  :~  [%ea 7 [7 [[1 ra] [0 1]] [9 2 [0 1]]]]
      [%eb 0 [7 [[1 rb] [0 1]] [9 2 [0 1]]]]
      [%ec 2 [7 [[1 rc] [0 1]] [9 2 [0 1]]]]
      [%ed 9 [11 [memo 1 5 6] [4 4 4 4 4 0 1]]]
      [%ee 9 [[11 [memo 1 5 7] [4 4 4 4 4 4 0 1]] [2 [0 1] [1 [4 4 4 4 4 4 0 1]]]]]
  ==
|-
?~  runs  0
=/  ref=*  .*(s.i.runs fol.i.runs)
=^  ton=tone  ..^poke  (eval-top [s fol]:i.runs ~)
~&  [nam.i.runs %ref ref %ton ton %same =(ton [%0 ref])]
$(runs t.runs)
