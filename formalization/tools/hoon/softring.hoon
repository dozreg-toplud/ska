::  softring.hoon (track I3, README Gaps 21.22, 2026-12-01): a soft call next
::  to a ring.  The soft model (`callLS`, `softEmit`) has no ring: `callLS`
::  crashes at a direct call with no memo key whose callee has a ring in
::  `call.cole`, and `softEmit` crashes at an entry with `rin` (the glue
::  track's "ring+soft" gap, read from the Hoon only).  This builds such
::  members on the real compiler.  The callee gets its ring from a `~%` root
::  core `%k` (fully known) with a `~/` gate `%g` in it: the analysis
::  registers both, and `+ska-cole-update` of the poke matches the gate's
::  `$` against the template (`[bat | k]`).
::  %ra  a `~/` gate whose `$` calls itself softly in tail position (f6 of
::       softopt.hoon in a registered gate): the soft call's callee has a
::       ring (`%jsf` expected)
::  %rb  the same with the call in a cons (`kin` %call: `%csf`, plain `%caf`)
::  %rc  an unregistered trap (no ring) that calls itself softly (f6) and
::       makes a plain direct call of the registered gate `g` (ring; `g`
::       loops, so +inlined keeps the call): the soft call and the ringed
::       call are different calls of one member (`%caf` and `%jsp`)
::  Run with the instrumented library as RUNHOON_LIB: a copy of
::  desk/lib/nock-compilation.hoon with, in +soft-emit, the line
::      ~&  [%soft-emit o=o kin=kin.s rin=rin.s req=(lent req.s) sur=sur.s]
::  right after `^+  gen`, and the line
::      ~&  [%soft-tries o=o kin=kin.s rin=rin.s tries=(lent tries)]
::  right before `?~  tries  (emir head.s ~ ops fin.hed)`.
::  Result (2026-12-01, 25 s): %ra entry kin %tail rin [/g/k 2] 1 try,
::  `%jsf` in the nary blocks; %rb kin %call rin [/g/k 2] 1 try, `%caf`
::  (plain) and `%csf`, `%csf` after +optimize; %rc rin ~ 1 try, `%jsp`,
::  and `%caf` for the call of g, both after +optimize.  Part B: all 8
::  runs %same.
::  Per case: `call.cole` after the poke, then per nary.cache entry the
::  counts of %caf %csf %jsf %jmf %csl %jsp %cal %jmp before and after
::  +optimize, and the raw blocks of an entry with a ring op.
::  Part B: +eval-top against +mink on known subjects.
::
=/  fa=*
  !=
  =>  ~
  =<  g
  ~%  %k  ~  ~
  |%
  ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))
  --
=/  fb=*
  !=
  =>  ~
  =<  g
  ~%  %k  ~  ~
  |%
  ++  g  ~/  %g  |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))
  --
=/  fc=*
  !=
  =>  ~
  =<  h
  ~%  %k  ~  ~
  |%
  ++  g  ~/  %g  |=(n=@ ?:(.=(n 0) 0 [n $(n 0)]))
  ++  h  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [(g i.s) -.-.j.s] $(i.s .+(i.s), j.s 5, k.s -.j.s))))
  --
=/  cases=(list [nam=@tas f=*])
  :~  [%ra fa]
      [%rb fb]
      [%rc fc]
  ==
=/  tags=(list @tas)  ~[%caf %csf %jsf %jmf %csl %jsp %cal %jmp]
=/  cnt
  |=  [t=@ n=*]
  ^-  @
  ?@  n  0
  %+  add  ?:(=(-.n t) 1 0)
  (add $(n -.n) $(n +.n))
=/  cnts
  |=  n=*
  ^-  (list [@tas @])
  (turn tags |=(t=@tas [t (cnt t n)]))
=/  ringy
  |=  n=*
  ^-  ?
  |(!=(0 (cnt %caf n)) !=(0 (cnt %csf n)) !=(0 (cnt %jsf n)) !=(0 (cnt %jmf n)))
=/  done-a=@
  |-  ^-  @
  ?~  cases  0
  =.  nary.cache.state  ~
  =.  mono.cache.state  ~
  =.  sure.cache.state  ~
  =.  inl.cache.state  ~
  =/  fol=*  [8 f.i.cases [9 2 [10 [6 [0 7]] [0 2]]]]
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
  ~&  [nam.i.cases %new (turn new |=([pax=path tem=sock clue=*] pax))]
  ~&  [nam.i.cases %cole (turn ~(tap by call.cole.jets.long-ska.state) |=([b=bell r=ring] [(mug b) r]))]
  =^  scc=(set bell)  sccs.cache.state
    (scc-of func calls.long-ska.state sccs.cache.state)
  =^  raw=straight  cache.state  (compiled-mono func scc)
  ~&  [nam.i.cases %mono %raw (cnts blocks.raw) %opt (cnts blocks:(optimize raw))]
  =/  cal  ~(tap by nary.cache.state)
  =/  dd=@
    |-  ^-  @
    ?~  cal  0
    =/  o  (optimize q.i.cal)
    =/  rin  (~(get by call.cole.jets.long-ska.state) p.i.cal)
    =/  sc  (~(get by sccs.cache.state) p.i.cal)
    ~&  :*  nam.i.cases  %nary  (mug p.i.cal)  %rin  rin  %scc  ?~(sc ~ `~(wyt in u.sc))
            %raw  (cnts blocks.q.i.cal)  %opt  (cnts blocks.o)  %need  `*`need.q.i.cal
        ==
    =/  bl  (sort ~(tap by blocks.q.i.cal) |=([a=[k=@ *] b=[k=@ *]] (lth k.a k.b)))
    =/  pr=@
      ?.  (ringy blocks.q.i.cal)  0
      |-  ^-  @
      ?~  bl  0
      ~&  [nam.i.cases %blk (mug p.i.cal) `*`i.bl]
      $(bl t.bl)
    $(cal t.cal)
  $(cases t.cases)
::  part B: the state is fresh again (part A ran inside its own trap)
=/  runs=(list [nam=@tas s=*])
  :~  [%ea [0 9 [[1 2] 3] 4]]
      [%ea [0 3 [[1 2] 3] 4]]
      [%ea [0 9 5 6]]
      [%eb [0 9 [[1 2] 3] 4]]
      [%eb [0 7 [[1 2] 3] 4]]
      [%ec [0 9 [[1 2] 3] 4]]
      [%ec [0 2 [[1 2] 3] 4]]
      [%ec [0 9 5 4]]
  ==
=/  fos=(map @tas *)  (malt `(list [@tas *])`~[[%ea fa] [%eb fb] [%ec fc]])
|-
?~  runs  0
=/  fol=*  [8 (~(got by fos) nam.i.runs) [9 2 [10 [6 [0 7]] [0 2]]]]
=/  ref=tone  (mink [s.i.runs fol] ~)
=^  ton=tone  ..^poke  (eval-top [s.i.runs fol] ~)
~&  [nam.i.runs s.i.runs %ref -.ref ?:(?=(%0 -.ref) product.ref ~) %ton -.ton ?:(?=(%0 -.ton) product.ton ~) %same ?:(?=(%0 -.ref) =(ton ref) =(-.ton -.ref))]
$(runs t.runs)
