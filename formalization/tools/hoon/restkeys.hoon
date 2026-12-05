::  restkeys.hoon (track D1, 2026-12-05): the two key clauses of `RestKeys`
::  (lemmas/Compiler/CompMonoLinkTop6.lean; the leaves `DireParts.restKeys` of
::  +compile-unary and `DireLeaves.naryKeys` of +compile-scc, LEDGER 10.2 rows
::  4 and 6) on the REGISTERED corpus.  The case list is empty: run it through
::  regport.py (`--spec topfin.hoon`).  After every poke, on the state it left:
::    %st   the two clauses at the state's own cache (what the gates the poke
::          ran have left)
::    %un   +scc-of and +compile-unary at EVERY key of the code table, from
::          the state's cache
::    %na   the same with +compile-scc
::    %fu   as %un, %fn as %na, FORCED (only when `force` is &): nary.cache,
::          mono.cache and sure.cache emptied first, inl.cache kept, so every
::          pair is a miss and the loop and its callees' compiles run
::  The clauses, on the cache `c` a gate returns:
::    su    every key of sure.c is a key of nary.c (a bell by type; the
::          clause of the leaf is "a bell")
::    sc    every key of sure.c is a key of the code table (more than asked)
::    in    every key of inl.c is a key of the code table (the value is a
::          nomm by type)
::  Rows [pairs returned grew su-bad sc-bad in-bad]; `grew`: nary.c has more
::  entries than the cache the gate was given (a miss).
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  force=?  &
=/  add6
  |=  [a=(list @ud) b=(list @ud)]
  ^-  (list @ud)
  ?~  a  b
  ?~  b  a
  [(add i.a i.b) $(a t.a, b t.b)]
=/  chk
  |=  [st=_state c=comp-cache]
  ^-  [su=? sc=? in=?]
  :+  (levy ~(tap in ~(key by sure.c)) |=(k=bell (~(has by nary.c) k)))
    (levy ~(tap in ~(key by sure.c)) |=(k=bell (~(has by code.long-ska.st) k)))
  (levy ~(tap in ~(key by inl.c)) |=(k=bell (~(has by code.long-ska.st) k)))
=/  try
  |=  [st=_state b=bell un=? fo=?]
  ^-  (list @ud)
  =/  ca=comp-cache  ?.(fo cache.st cache.st(nary ~, mono ~, sure ~))
  =/  r
    %-  mule  |.
    ^-  comp-cache
    =/  q  (scc-of b calls.long-ska.st sccs.ca)
    ?:  un
      cache:(compile-unary b -.q [code jets calls]:long-ska.st jets-hot.st ca(sccs +.q))
    cache:(compile-scc -.q [code jets calls]:long-ska.st jets-hot.st ca(sccs +.q))
  ?.  ?=(%& -.r)  ~[1 0 0 0 0 0]
  =/  c=comp-cache  p.r
  =/  k  (chk st c)
  =/  gr=?  (gth ~(wyt by nary.c) ~(wyt by nary.ca))
  ~?  |(!su.k !sc.k !in.k)  [%bad (mug b) %un un %fo fo %su su.k %sc sc.k %in in.k]
  ~[1 1 ?:(gr 1 0) ?:(su.k 0 1) ?:(sc.k 0 1) ?:(in.k 0 1)]
=|  [ts=(list @ud) tu=(list @ud) tn=(list @ud) tfu=(list @ud) tfn=(list @ud)]
|-
?~  cmds
  ~&  [%d1sum %pairs-ret-grew-su-sc-in %st ts %un tu %na tn %fu tfu %fn tfn]
  0
=^  p  ..poke  (poke ovo.i.cmds)
=/  st  state
=/  ks=(list bell)  ~(tap in ~(key by code.long-ska.st))
=/  k0  (chk st cache.st)
=/  rs=(list @ud)  ~[1 1 0 ?:(su.k0 0 1) ?:(sc.k0 0 1) ?:(in.k0 0 1)]
=/  run
  |=  [un=? fo=?]
  ^-  (list @ud)
  =|  acc=(list @ud)
  =/  l  ks
  |-  ^+  acc
  ?~  l  acc
  $(l t.l, acc (add6 acc (try st i.l un fo)))
=/  ru  (run & |)
=/  rn  (run | |)
=/  rfu  ?.(force ~ (run & &))
=/  rfn  ?.(force ~ (run | &))
~&  [%d1poke nam.i.cmds %keys (lent ks) %hot0 =(~ jets-hot.st) %st rs %un ru %na rn %fu rfu %fn rfn]
$(cmds t.cmds, ts (add6 ts rs), tu (add6 tu ru), tn (add6 tn rn), tfu (add6 tfu rfu), tfn (add6 tfn rfn))
