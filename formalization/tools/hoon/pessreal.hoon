::  Track I5 (LEDGER 10 `scc`, 2026-12-01): does the final pass of
::  +compile-scc-in pessimize on REAL code (see pessfinal.py)?  Run with an
::  instrumented copy of the library as RUNHOON_LIB: one line inserted in
::  `member` of +compile-scc-in, right after
::      =/  need-pessimized
::        (msg-need-ord-kept need-new need.u.s-previous cape.less.b)
::  namely
::      ~?  &(done !=(need-pessimized need-new))  [%pess-final (mug b)]
::  Per case: the poke and +compiled-mono of a call of a gate of hoon.hoon
::  on an unknown sample (jets-hot empty: the bodies are compiled), then the
::  size of nary.cache.  Result (pessreal.txt, 2026-12-01, 80 s): cue 32
::  n-ary functions, jam 31, flop 3, mink 13: none pessimized; ream (the
::  parser) 839: EIGHT pessimized.
::
=/  cases=(list [nam=@tas gat=*])
  :~  [%cue cue]
      [%jam jam]
      [%flop flop]
      [%mink mink]
      [%ream ream]
  ==
|-  ^-  @
?~  cases  0
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  [8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
~&  [%pr nam.i.cases %nary ~(wyt by nary.cache.state)]
$(cases t.cases)
