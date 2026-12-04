::  topfin.hoon (track X6, 2026-12-04): `hT.fin`, the record `SccFinal`
::  (lemmas/Glue/SccLeaf.lean 158), at the pairs it asks BEYOND those a poke
::  opens.  It is asked at every state of `I17` (reached) and EVERY bell `b`:
::  `+scc-of b`, then `+compile-scc` on that SCC from the state's cache.  A
::  poke opens that pair by `[%dire b |]` only where `b` has no nary.cache
::  entry; at a key with an entry the poke returns the entry, and at a bell
::  that is no key it crashes (direoff.hoon %off; there the crash may come
::  from +optimize, after +compile-scc).  The case list is empty: run it
::  through regport.py (the registered corpus).  After every poke, on the
::  state it left, for every key `b` of the code table (%key) and for bells
::  that are no keys (%off: per key k of the first 6, k with the formula
::  [fol 0 1], [[1 0] fol], the sock [| 0], and [[& 42] [0 1]]):
::    %ret    +scc-of and +compile-scc return (under mule)
::    %mono   mono.cache is kept (field `mono`)
::    %in     the returned map is inside the new nary.cache (field `ret`)
::    %old    every entry of the new nary.cache is the old one or NEW at a key
::            of code (the executable half of field `nary`: `realOf code b'`)
::    %moved  an entry of the old nary.cache whose straight changed (there
::            the field asks the soft model to give the NEW straight)
::  Rows [pairs returned mono-bad in-bad old-bad moved].
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  add6
  |=  [a=(list @ud) b=(list @ud)]
  ^-  (list @ud)
  ?~  a  b
  ?~  b  a
  [(add i.a i.b) $(a t.a, b t.b)]
=/  try
  |=  [st=_state b=bell]
  ^-  (list @ud)
  =/  r
    %-  mule  |.
    =/  q  (scc-of b calls.long-ska.st sccs.cache.st)
    (compile-scc -.q [code jets calls]:long-ska.st jets-hot.st cache.st(sccs +.q))
  ?.  ?=(%& -.r)  ~[1 0 0 0 0 0]
  =/  m=(map bell straight)  -.p.r
  =/  c=comp-cache  cache.p.r
  =/  ca=comp-cache  cache.st
  =/  mo=?  (levy ~(tap by mono.c) |=([k=bell v=straight] =((~(get by mono.ca) k) `v)))
  =/  in=?  (levy ~(tap by m) |=([k=bell v=straight] =((~(get by nary.c) k) `v)))
  =/  ol=?
    %+  levy  ~(tap by nary.c)
    |=  [k=bell v=straight]
    |(=((~(get by nary.ca) k) `v) &(!(~(has by nary.ca) k) (~(has by code.long-ska.st) k)))
  =/  mv=?
    %+  lien  ~(tap by nary.c)
    |=([k=bell v=straight] &((~(has by nary.ca) k) !=((~(get by nary.ca) k) `v)))
  ~?  |(!mo !in !ol mv)  [%bad (mug b) %mono mo %in in %old ol %moved mv]
  ~[1 1 ?:(mo 0 1) ?:(in 0 1) ?:(ol 0 1) ?:(mv 1 0)]
=|  [tk=(list @ud) to=(list @ud)]
|-
?~  cmds
  ~&  [%x6fin %pairs-ret-mono-in-old-moved %key tk %off to]
  0
=^  p  ..poke  (poke ovo.i.cmds)
=/  st  state
=/  cod  code.long-ska.st
=/  ks=(list bell)  ~(tap in ~(key by cod))
=/  rk=(list @ud)
  =|  acc=(list @ud)
  |-  ^+  acc
  ?~  ks  acc
  $(ks t.ks, acc (add6 acc (try st i.ks)))
=/  offs=(list bell)
  =/  l=(list bell)  (scag 6 ~(tap in ~(key by cod)))
  =/  acc=(list bell)  ~[[[& 42] [0 1]]]
  |-  ^-  (list bell)
  ?~  l  acc
  =/  k=bell  i.l
  $(l t.l, acc [[less.k [fol.k 0 1]] [less.k [[1 0] fol.k]] [[| 0] fol.k] acc])
=.  offs  (skip offs |=(b=bell (~(has by cod) b)))
=/  ro=(list @ud)
  =|  acc=(list @ud)
  |-  ^+  acc
  ?~  offs  acc
  $(offs t.offs, acc (add6 acc (try st i.offs)))
~&  [%x6poke nam.i.cmds %keys (lent ~(tap in ~(key by cod))) %key rk %off ro]
$(cmds t.cmds, tk (add6 tk rk), to (add6 to ro))
