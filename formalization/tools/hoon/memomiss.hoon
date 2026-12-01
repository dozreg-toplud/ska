::  memomiss.hoon (track K8, README Gaps 19 (h), 2026-12-01): a memo-keyed
::  direct call with a CELL key whose callee has NOT been compiled.  In +run
::  b-ned is this+~ on a cell key (no +callee-need, so no compile of the
::  callee), and +callee-sure reads sure.cache with +gut (default [%none ~]).
::  Part A, fresh state, unknown subject [| 0], the route of memodump.hoon:
::  per root, before and after +compiled-mono / +compiled-nary, whether
::  nary.cache and sure.cache hold the callee, then the raw blocks.  Callees
::  are formulas no earlier case compiled.  Part B: +eval-top on known
::  subjects (the %full poke, then at run time %csm goes to %csl, whose
::  [%dire b &] compiles the callee), against .*, and whether nary.cache /
::  mono.cache hold the callee before and after.
::  2026-12-01 (K9): +has takes the state as an argument; before, it read
::  the state of its own context (the fresh one), so part A's %before /
::  %after lines did not see the pokes (memoscc.hoon %sd checks it again).
::
=/  memo=@  %memo
=/  cases=(list [nam=@tas fol=*])
  :~  [%ka [11 [memo 1 5 6] [4 0 1]]]
      [%kn [4 [11 [memo 1 5 7] [4 4 0 1]]]]
      [%kc [[11 [memo 1 5 8] [4 4 4 0 1]] [0 1]]]
      [%ks [11 [memo 1 5 9] [[4 0 2] [4 0 3]]]]
      [%kb [6 [5 [0 1] 1 5] [11 [memo 1 6 6] [4 4 4 4 0 1]] [1 0]]]
  ==
=/  dump
  |=  [tag=@tas s=straight]
  =/  bl  (sort ~(tap by blocks.s) |=([a=[k=@ *] b=[k=@ *]] (lth k.a k.b)))
  ~&  [tag %need need.s %nargs n-args.s]
  |-  ^-  @
  ?~  bl  0
  ~&  [tag %raw `*`i.bl]
  $(bl t.bl)
=/  has
  |=  [nam=@tas tag=@tas cs=(set bell) st=_state]
  =/  l  ~(tap in cs)
  |-  ^-  @
  ?~  l  0
  ~&  :*  nam  tag  fol.i.l
          %nary  (~(has by nary.cache.st) i.l)
          %mono  (~(has by mono.cache.st) i.l)
          %sure  (~(get by sure.cache.st) i.l)
      ==
  $(l t.l)
~&  [%fresh %nary ~(wyt by nary.cache.state) %sure ~(wyt by sure.cache.state)]
=/  cs  cases
=/  done-a=@
  |-  ^-  @
  ?~  cs  0
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[| 0] ?>(?=(^ fol.i.cs) fol.i.cs)] long-ska.state ~(key by jets-hot.state))
  =/  cal=(set bell)  (~(gut by calls.long-ska.state) func ~)
  ~&  [nam.i.cs %nomm nomm:(~(got by code.long-ska.state) func)]
  =/  h0  (has nam.i.cs %before cal state)
  =^  scc=(set bell)  sccs.cache.state
    (scc-of func calls.long-ska.state sccs.cache.state)
  =^  raw=straight  cache.state  (compiled-mono func scc)
  =/  h1  (has nam.i.cs %after-mono cal state)
  =^  nar=straight  cache.state  (compiled-nary func scc)
  =/  h2  (has nam.i.cs %after-nary cal state)
  =/  m  (dump (cat 3 nam.i.cs '-mono') raw)
  =/  n  (dump (cat 3 nam.i.cs '-nary') nar)
  $(cs t.cs)
::  part B: the state is fresh again (part A ran inside its own trap)
=/  runs=(list [nam=@tas s=* fol=*])
  :~  [%ea 41 [11 [memo 1 5 6] [4 0 1]]]
      [%eb [7 8] [11 [memo 1 5 6] [[4 0 2] [4 0 3]]]]
      [%ec [7 8] [[0 3] [11 [memo 1 [0 2]] [4 0 2]]]]
      [%ed 9 [4 [11 [memo 1 5 6] [4 0 1]]]]
  ==
|-
?~  runs  0
=/  ref=*  .*(s.i.runs fol.i.runs)
=^  ton=tone  ..^poke  (eval-top [s fol]:i.runs ~)
=/  ent=(list bell)  ~(tap in ~(key by code.long-ska.state))
~&  [nam.i.runs %ref ref %ton ton %same =(ton [%0 ref])]
=/  l  ent
=/  hh
  |-  ^-  @
  ?~  l  0
  ~&  [nam.i.runs %entry fol.i.l %nary (~(has by nary.cache.state) i.l) %mono (~(has by mono.cache.state) i.l) %sure (~(get by sure.cache.state) i.l)]
  $(l t.l)
$(runs t.runs)
