::  Track I (README Gaps 21.22, LEDGER 10 `scc`, 2026-11-30): does the n-ary
::  form of an SCC whose member makes a soft call WITH TRIES hold a
::  subject-version call (%csl / %jsp, the block `pes` of +soft-emit) after
::  +optimize?  The n-ary reference `finishLFCR` (`callLR`, mono |) never
::  makes %csl without a memo key, nor %jsp.  Cases of `sccreal.py --flag`:
::  f6 and q1 (+soft-free &: tries last), q5 (+soft-free |: the flag path).
::  Per case: the poke and +compiled-mono of the gate call, as sccreal.py;
::  then per nary.cache entry the count of %csl / %jsp cells in its blocks
::  before and after +optimize, and the need.
::
=/  cases=(list [nam=@tas gat=*])
  :~  :-  %f6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %q1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s 0) 0 $(i.s .+(i.s), j.s +.k.s, k.s +.k.s)))))
      :-  %q5  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
  ==
=/  cnt
  |=  n=*
  ^-  @
  ?@  n  0
  %+  add  ?:(|(=(-.n %csl) =(-.n %jsp)) 1 0)
  (add $(n -.n) $(n +.n))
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
=/  cal  ~(tap by nary.cache.state)
=/  dd=@
  |-  ^-  @
  ?~  cal  0
  =/  o  (optimize q.i.cal)
  ~&  [%so nam.i.cases %raw (cnt blocks.q.i.cal) %opt (cnt blocks.o) %blocks ~(wyt by blocks.o) %need `*`need.o]
  $(cal t.cal)
$(cases t.cases)
