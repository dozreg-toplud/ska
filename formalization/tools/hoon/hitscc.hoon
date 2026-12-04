::  hitscc.hoon (track I22, 2026-12-04, LEDGER 10.3): a REACHED state and a key at which the call of
::  +compile-scc-in inside +compile-unary HITS nary.cache on an SCC of more than one bell.
::  One %full poke of a formula that calls two mutually recursive gates; then, at every key of
::  nary.cache, the SCC that +scc-of gives, whether every member has a nary.cache entry (the test
::  of +compile-scc-in), and +compile-scc-in itself on that sample; then a %dire poke of the key
::  at `mono` & (which runs +compile-unary: no mono.cache entry).
=/  hc  ..ride
=/  fol
  =>  [s=*@ hc]
  !=
  =<  (ev s)
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  k0  ..poke
=/  r1  (poke:k0 [%full [5 hc] fol])
=/  k1  +.r1
=/  st  state:k1
=/  keys=(list bell)  ~(tap in ~(key by nary.cache.st))
=/  big=(list bell)
  %+  skim  keys
  |=  b=bell
  (gth ~(wyt in -:(scc-of b calls.long-ska.st sccs.cache.st)) 1)
~&  [%i22 %keys (lent keys) %in-big-scc (lent big) %mono-keys ~(wyt by mono.cache.st) %hot-nil =(~ jets-hot.st)]
?~  big  0
=/  b=bell  i.big
=/  q  (scc-of b calls.long-ska.st sccs.cache.st)
=/  ca  cache.st(sccs +.q)
=/  r  (compile-scc-in -.q [code jets calls]:long-ska.st jets-hot.st ca)
~&  :*  %i22  %key  (mug b)  %scc  ~(wyt in -.q)
        %every-member-in-nary  (levy ~(tap in -.q) ~(has by nary.cache.st))
        %key-of-code  (~(has by code.long-ska.st) b)
        %mono-entry  (~(has by mono.cache.st) b)
        %csi-map-size  ~(wyt by -.r)  %csi-cache-unchanged  =(ca +.r)
    ==
=/  r2  (mule |.((poke:k1 [%dire b &])))
~&  [%i22 %dire-poke-returned -.r2]
?.  ?=(%& -.r2)  0
=/  st2  state:+.p.r2
~&  [%i22 %after-dire %mono-entry (~(has by mono.cache.st2) b) %nary-same =(nary.cache.st nary.cache.st2)]
0
