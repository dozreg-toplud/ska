::  direoffm.hoon (track N, 2026-12-01): the model half of the leaf
::  DireOnKeys at the bells +validate-bell rejects that a Lean Bell can
::  be (the sock %void, an atom formula).  The model does not validate: it
::  runs +scc-of, then +compiled-mono / +compiled-nary, on the raw noun.
::  Here, at the state after each of 5 %full pokes and a %fast, the same
::  gates slammed untyped (slum) under mule on 4 such bells that are not
::  keys: [%void 0 1], [[& 0] 0], [%void 0], [%void fol-of-a-key].
::  Each line: [%n poke bell %scc scc-of-returned %mono mono-returned
::  %nary nary-returned]; the model's %dire returns only if %scc and the
::  flag's gate return.  Last line: [%done %returned count].
=/  fc=*
  !=
  =>  ~
  =<  b
  ~%  %c  ~  ~
  |%
  ++  a  42
  ++  b  [a 3]
  --
=/  dec=*  [8 [1 0] 8 [1 6 [5 [0 30] 4 0 6] [0 6] 9 2 10 [6 4 0 6] 0 1] 9 2 0 1]
=/  ovos=(list *)
  :~  [%full 0 [4 0 1]]
      [%full 0 fc]
      [%full 7 dec]
      [%fast | ~]
      [%full [0 [4 0 1]] [2 [0 2] 0 3]]
      [%full 9 [6 [5 [0 1] 1 0] [1 0] 0 0]]
  ==
=|  n=@ud
=|  tot=@ud
|-
?~  ovos
  ~&  [%done %returned tot]
  0
=^  p  ..poke  (poke i.ovos)
=/  ks=(list *)  ~(tap in ~(key by code.long-ska.state))
=/  kf=*  ?~(ks [0 1] +.i.ks)
=/  bs=(list *)  ~[[%void [0 1]] [[& 0] 0] [%void 0] [%void kf]]
=/  res=(list [* ? ? ?])
  %+  turn  bs
  |=  b=*
  ^-  [* ? ? ?]
  =/  sc  (mule |.((slum scc-of [b calls.long-ska.state sccs.cache.state])))
  ?:  ?=(%| -.sc)  [b | | |]
  =/  scc=*  -.p.sc
  =/  rm  (mule |.((slum compiled-mono [b scc])))
  =/  rn  (mule |.((slum compiled-nary [b scc])))
  [b & ?=(%& -.rm) ?=(%& -.rn)]
=/  cnt=@ud  (lent (skim res |=([* s=? m=? y=?] &(s |(m y)))))
~&  [%n n (turn res |=([b=* s=? m=? y=?] [b %scc s %mono m %nary y]))]
$(ovos t.ovos, n +(n), tot (add tot cnt))
