::  direoff.hoon (track N, 2026-12-01): the leaf DireOnKeys of
::  lemmas/Glue/PokeDireReach.lean: a %dire poke returns only at a valid key
::  of code.  The pokes of hotempty.hoon without its %jets (the statement
::  admits %full and %fast; %dire here is on keys, as the interpreter's).
::  After each poke, on the state it left:
::    %kval  every key of code is kept unchanged by +validate-bell
::    %mkey  every key of mono.cache is a key of code
::    %nkey  every key of nary.cache is a key of code
::    %off   [%dire b m] crashes (under mule), at both flags, on bells that
::           +validate-bell keeps and that are not keys: per key k (at most
::           6 keys) k with the formula [fol 0 1], k with the formula
::           [[1 0] fol], k with the sock [| 0] when that is no key, and
::           the fixed bells [[& 42] [0 1]], [[| 0] [4 0 1]]
::    %bad   [%dire b m] crashes on [%void fol] and on a key with the
::           formula 0 (bells +validate-bell rejects)
::    %ret   the count of off-key pokes that RETURNED (must be 0)
::  The last line is [%done %pokes n %ret total %notok lines-with-a-false].
=/  fk=*
  !=
  =>  ~
  =<  a
  ~%  %k  ~  ~
  |%
  ++  a  42
  --
=/  fc=*
  !=
  =>  ~
  =<  b
  ~%  %c  ~  ~
  |%
  ++  a  42
  ++  b  [a 3]
  --
=/  fw=*   [6 [0 6] [0 23] 2 [10 [6 1 0] 0 1] 0 10]
=/  fm2=*  [6 [0 7] [0 22] 2 [10 [7 1 0] 0 1] 0 10]
=/  fid=*  [8 [2 [10 [6 1 0] 0 1] 0 10] 1 fm2]
=/  dec=*  [8 [1 0] 8 [1 6 [5 [0 30] 4 0 6] [0 6] 9 2 10 [6 4 0 6] 0 1] 9 2 0 1]
=/  even=*  [6 [5 [1 0] 0 6] [1 0] 6 [5 [1 1] 0 6] [1 1] 9 2 10 [6 8 [9 2 10 [6 0 14] 0 7] 9 2 0 1] 0 1]
=/  ma=*  [6 [3 [0 3]] [9 5 [10 [3 [0 7]] [0 1]]] [1 0]]
=/  mb=*  [6 [3 [0 3]] [9 4 [10 [3 [0 7]] [0 1]]] [1 1]]
=/  mc=*  [6 [3 [0 3]] [8 [9 5 [10 [3 [0 7]] [0 1]]] [9 4 [10 [3 [0 15]] [0 3]]]] [1 2]]
=/  tmm=sock  [& [[ma mb] [1 2 3 4 5 6 0]]]
=/  tmc=sock  [& [[mc mb] [1 2 3 4 5 6 0]]]
=/  cmds=(list $%([%f s=* f=*] [%d k=@ m=?] [%a r=? p=(list [path sock])]))
  :~  [%f 0 fk]
      [%f 0 [4 0 1]]
      [%f 0 fc]
      [%f [0 [fid [fw fm2]]] [0 0]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a | ~[[/mm tmm]]]
      [%f 7 dec]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%d 0 &]
      [%d 1 |]
      [%f 0 fc]
      [%f [0 [fid [fw fm2]]] fid]
      [%f [even [5 0]] [9 2 0 1]]
      [%a & ~[[/mm tmm]]]
      [%d 2 &]
      [%f [[ma mb] [9 8 7 0]] [9 5 [0 1]]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%f 9 [6 [5 [0 1] 1 0] [1 0] 0 0]]
      [%d 3 |]
      [%f 3 [11 1.886.217.588 [1 0]]]
      [%a | ~[[/mc tmc]]]
      [%d 5 &]
      [%f [0 [fw fm2]] [2 [0 1] 0 2]]
      [%d 4 &]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a & ~]
      [%a | ~[[/mm tmm]]]
      [%d 6 |]
      [%f 0 fc]
      [%a | ~[[/mc tmc]]]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
  ==
=/  vbell
  |=  n=*
  ^-  ?
  =/  r  (mule |.((validate-bell n)))
  ?:  ?=(%| -.r)  |
  =(n p.r)
=|  n=@ud
=|  tot=@ud
=|  nok=@ud
|-
?~  cmds
  ~&  [%done %pokes n %ret tot %notok nok]
  0
=/  c  i.cmds
=/  ovo=*
  ?-    -.c
      %f  [%full s.c ;;(^ f.c)]
      %a  [%fast r.c p.c]
      %d
    =/  ks=(list bell)  ~(tap in ~(key by code.long-ska.state))
    [%dire (snag (mod k.c (lent ks)) ks) m.c]
  ==
=^  p  ..poke  (poke ovo)
=/  cod  code.long-ska.state
=/  ks=(list bell)  ~(tap in ~(key by cod))
=/  ok-kval=?  (levy ks |=(b=bell (vbell b)))
=/  ok-mkey=?  (levy ~(tap in ~(key by mono.cache.state)) |=(b=bell (~(has by cod) b)))
=/  ok-nkey=?  (levy ~(tap in ~(key by nary.cache.state)) |=(b=bell (~(has by cod) b)))
=/  offs=(list *)
  =/  l=(list bell)  (scag 6 ks)
  =/  acc=(list *)  ~[[[& 42] [0 1]] [[| 0] [4 0 1]]]
  |-  ^-  (list *)
  ?~  l  acc
  =/  k=*  i.l
  $(l t.l, acc [[-.k [+.k 0 1]] [-.k [[1 0] +.k]] [[| 0] +.k] acc])
=.  offs  (skim offs |=(b=* &((vbell b) !(~(has by cod) ;;(bell b)))))
=/  rets=(list [* ?])
  %-  zing
  %+  turn  offs
  |=  b=*
  ^-  (list [* ?])
  %+  murn  `(list ?)`~[& |]
  |=  m=?
  ^-  (unit [* ?])
  =/  r  (mule |.((poke [%dire b m])))
  ?:  ?=(%| -.r)  ~
  `[b m]
=/  bads=(list *)
  =/  k=*  ?~(ks [[& 0] [0 1]] i.ks)
  ~[[%void +.k] [-.k 0] [[2 0] +.k]]
=/  ok-bad=?
  %+  levy  bads
  |=  b=*
  =/  r1  (mule |.((poke [%dire b &])))
  =/  r2  (mule |.((poke [%dire b |])))
  &(?=(%| -.r1) ?=(%| -.r2))
~&  :*  %n  n  -.c  %keys  (lent ks)  %kval  ok-kval  %mkey  ok-mkey  %nkey  ok-nkey
        %off  (lent offs)  %ret  (lent rets)  %bad  ok-bad
        %caches  ~(wyt by mono.cache.state)  ~(wyt by nary.cache.state)
    ==
~?  ?=(^ rets)  [%returned rets]
=/  allok=?  &(ok-kval ok-mkey ok-nkey ok-bad =(~ rets))
$(cmds t.cmds, n +(n), tot (add tot (lent rets)), nok ?:(allok nok +(nok)))
