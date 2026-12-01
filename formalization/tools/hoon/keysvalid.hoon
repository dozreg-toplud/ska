::  keysvalid.hoon (track P11, 2026-12-01): the leaf SkaKeysValid of
::  lemmas/Glue/PokeDireReach.lean: +ska-poke adds only bells that
::  +validate-bell keeps (the sock is no %void, the formula is a cell).
::  %full pokes whose code calls on a subject that crashed (a %void sock),
::  on a formula that is an atom, and after a crash; after each poke that
::  returns, %kval: every key of code is kept unchanged by +validate-bell.
::  The last line is [%done %pokes n %crashed c %notok lines-with-a-false].
=/  cmds=(list [s=* f=*])
  :~  [0 [2 [0 0] [1 [0 1]]]]
      [0 [2 [1 5] [1 0]]]
      [0 [2 [0 1] [1 7]]]
      [0 [7 [0 0] [2 [0 1] [1 [0 1]]]]]
      [0 [6 [1 0] [2 [0 0] [1 [4 0 1]]] [1 0]]]
      [0 [6 [1 1] [2 [0 0] [1 [4 0 1]]] [1 0]]]
      [[0 0] [2 [[0 0] [0 1]] [1 [0 3]]]]
      [0 [8 [0 0] [2 [0 1] [1 [0 2]]]]]
      [0 [2 [1 1] [2 [1 0] [1 [1 [0 1]]]]]]
      [0 [2 [1 1] [2 [1 0] [1 [1 0]]]]]
      [[4 0 1] [2 [0 0] [0 1]]]
      [[[0 1] 7] [6 [3 0 3] [2 [0 3] [0 2]] [2 [0 3] [0 3]]]]
      [0 [2 [2 [0 0] [1 [0 1]]] [1 [0 1]]]]
      [0 [2 [1 0] [1 [2 [0 0] [1 0]]]]]
      [0 [2 [1 0] [1 [2 [0 1] [1 0]]]]]
      [0 [11 [%memo [1 0]] [2 [0 0] [1 [0 1]]]]]
      [5 [6 [5 [0 1] [1 5]] [2 [0 0] [1 [0 1]]] [2 [0 1] [1 [0 0]]]]]
      [5 [6 [5 [0 1] [1 6]] [2 [0 1] [1 [0 0]]] [2 [0 1] [1 [2 [0 0] [1 [0 1]]]]]]]
  ==
=/  vbell
  |=  n=*
  ^-  ?
  =/  r  (mule |.((validate-bell n)))
  ?:  ?=(%| -.r)  |
  =(n p.r)
=|  n=@ud
=|  cra=@ud
=|  nok=@ud
|-
?~  cmds
  ~&  [%done %pokes n %crashed cra %notok nok]
  0
=/  ovo=*  [%full s.i.cmds ;;(^ f.i.cmds)]
=/  r  (mule |.((poke ovo)))
?:  ?=(%| -.r)
  ~&  [%n n %crash]
  $(cmds t.cmds, n +(n), cra +(cra))
=.  ..poke  +.p.r
=/  ks=(list bell)  ~(tap in ~(key by code.long-ska.state))
=/  bad=(list bell)  (skip ks |=(b=bell (vbell b)))
~&  [%n n %keys (lent ks) %kval =(~ bad)]
~?  ?=(^ bad)  [%bad bad]
$(cmds t.cmds, n +(n), nok ?~(bad nok +(nok)))
