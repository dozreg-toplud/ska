::  unaryenv.hoon (track G3, lemmas/Glue/Instance17.lean, FINDING 2): the
::  leaf `UnaryEnvIsR D hz` (lemmas/Glue/Assemble16.lean) asks the
::  whole-subject compile of a hint-free key to give the same code under
::  EVERY `need`.  Here, on the real compiler, at states reached by %full
::  pokes (jets-hot stays ~): the hint-free code entries that hold a direct
::  call with no memo key (`[%2 p q [~ b ~]]`), and for each such call the
::  need of the callee in nary.cache (what `+compile-unary` reads).  The
::  needs are not all one shape, so the environment matters at reached keys.
=/  fc=*
  !=
  =>  ~
  =<  b
  ~%  %c  ~  ~
  |%
  ++  a  42
  ++  b  [a 3]
  --
=/  fg=*
  !=
  =>  ~
  =<  (f 3 4)
  |%
  ++  f  |=([a=@ b=@] [b a])
  --
=/  dec=*  [8 [1 0] 8 [1 6 [5 [0 30] 4 0 6] [0 6] 9 2 10 [6 4 0 6] 0 1] 9 2 0 1]
=/  even=*  [6 [5 [1 0] 0 6] [1 0] 6 [5 [1 1] 0 6] [1 1] 9 2 10 [6 8 [9 2 10 [6 0 14] 0 7] 9 2 0 1] 0 1]
=/  cmds=(list [s=* f=*])
  :~  [0 fc]
      [0 fg]
      [7 dec]
      [[even [5 0]] [9 2 0 1]]
  ==
=/  noh
  |=  n=*
  ^-  ?
  ?@  n  &
  ?^  -.n  &($(n -.n) $(n +.n))
  ?+  -.n  &
    %2   &($(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   &($(n +<.n) $(n +>.n))
    %6   &($(n +<.n) $(n +>-.n) $(n +>+.n))
    %7   &($(n +<.n) $(n +>.n))
    %10  &($(n +<+.n) $(n +>.n))
    %11  |
    %12  |
    %mean  |
  ==
=/  dcs
  |=  n=*
  ^-  (list *)
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   =/  inf=*  +>+.n
         =/  r=(list *)  (weld $(n +<.n) $(n +>-.n))
         ?:  ?=(@ inf)  r
         ?.  =(0 +>.inf)  r
         [+<.inf r]
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
  ==
=|  n=@ud
|-
?~  cmds
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.state)
  =/  hf=(list [b=bell e=code-entry])  (skim ent |=([b=bell e=code-entry] (noh `*`nomm.e)))
  =/  nar=*  nary.cache.state
  =/  nds=(list *)
    %-  zing
    %+  turn  hf
    |=  [b=bell e=code-entry]
    ^-  (list *)
    %+  turn  (dcs `*`nomm.e)
    |=  c=*
    =/  u  (~(get by ;;((map * *) nar)) c)
    ?~(u %absent -.u.u)
  =/  keys=@ud  (lent (skip hf |=([b=bell e=code-entry] =(~ (dcs `*`nomm.e)))))
  ~&  [%entries (lent ent) %hintfree (lent hf) %keys-with-direct-call keys %calls (lent nds) %hot0 =(~ jets-hot.state)]
  ~&  [%distinct-callee-needs ~(tap in (silt nds))]
  0
=^  p  ..poke  (poke [%full s.i.cmds ;;(^ f.i.cmds)])
$(cmds t.cmds, n +(n))
