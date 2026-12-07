::  hotunary.hoon (track T3, 2026-12-07, TEST ONLY): +compile-unary with
::  jets-hot NOT ~, on the registered corpus.  The case list is empty: run it
::  through regport.py with the spec of topopt.hoon (the boot poke of hoon.hoon,
::  then gates poked through their arms), mode 0 or 1 (the line `=/  mode`):
::    regport.py hotunary.hoon OUT --set all --spec topopt.hoon
::    heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/test.hoon SECS > OUT/out.txt
::  Right after the boot (a %full of hoon-fol, at jets-hot ~) the driver pokes
::  [%jets hl]:
::    mode 0: hl = ~[[[/dec/one/k135 2] need]], the ring of dec's $ (as
::            sccreal.py --hot, track X14);
::    mode 1: AFTER THE LAST CASE (call.cole holds no ring after the boot),
::            hl = every ring that call.cole holds then;
::  need = [%both [%none ~] [%both [%this ~] [%none ~]]] (the sample whole).
::  Every case is poked as [%full ..] (+compiled-mono, so +compile-unary on a
::  miss), and after the last case (and mode 1's %jets) [%dire b &] at every
::  key b of code that the boot did not have (under mule: a crash is counted,
::  the run goes on).  So every +compile-unary after the %jets poke runs with
::  jets-hot not ~.
::  Prints:
::    [%t3 %jets n-rings mono nary drop]   after the %jets poke: the rings
::          made hot, the sizes of the caches left, the bells dropped (stale)
::    [%t3 %dire n-ok n-crash]            the %dire sweep
::    rawinvdump.hoon's records for every [b s] of mono.cache (kind 1) and
::    nary.cache (kind 0): [%o3 %case i kind n-args (mug b) (mug s) ok] and
::    [%o3 %blk i blocks] (bells and noun payloads as mugs, as there; so
::    rawinvdump.py --dump reads this output unchanged)
::    [%t3 %flag i new nhot nring same sameh]   new: 1 when the entry was made after
::          the %jets poke (it was not in the cache right after it), so by a
::          compile at jets-hot not ~; nhot / nring: the ring ops (%caf %csf
::          %jmf %jsf) of the straight whose ring is in jets-hot / all; same: for
::          a NEW mono entry with nhot not 0 (a cold compile per entry is too
::          slow for all), 1 when a COLD +compile-unary of its bell at
::          jets-hot ~ (empty cache, its SCC from +scc-of) gives the same
::          straight, 0 when it differs, 2 when that compile crashes; 3 else;
::          sameh: the same for a cold compile at the state's jets-hot
::    [%o3 %total mono nary]
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  mode=@ud  0
=/  hneed=need-ordered  [%both [%none ~] [%both [%this ~] [%none ~]]]
=/  bm
  |=  a=bell
  ^-  bell
  [[| ~] [(mug a) 0]]
=/  bp
  |=  p=pole
  ^-  pole
  ?+  -.p  p
    %imm  p(n (mug n.p))
    %hsp  p(f (mug f.p))
    %hse  p(f (mug f.p))
    %hdp  p(f (mug f.p))
    %hde  p(f (mug f.p))
    %hmp  p(a (bm a.p), f (mug f.p))
    %hme  p(a (bm a.p), f (mug f.p))
    %hcp  p(n (mug n.p), f (mug f.p))
    %hce  p(n (mug n.p), f (mug f.p))
    %cal  p(a (bm a.p))
    %caf  p(a (bm a.p))
    %cam  p(a (bm a.p), k (mug k.p))
    %csl  p(a (bm a.p))
    %csf  p(a (bm a.p))
    %csm  p(a (bm a.p), k (mug k.p))
  ==
=/  bt
  |=  t=termin
  ^-  termin
  ?+  -.t  t
    %jmp  t(a (bm a.t))
    %jmf  t(a (bm a.t))
    %jsp  t(a (bm a.t))
    %jsf  t(a (bm a.t))
  ==
=/  bs
  |=  m=(map @uwoo blob)
  ^-  (list [@uwoo blob])
  %+  turn  ~(tap by m)
  |=  [k=@uwoo b=blob]
  [k b(body (turn body.b bp), fin (bt fin.b))]
::  the rings of the ring ops of a straight
::
=/  rops
  |=  s=straight
  ^-  (list ring)
  %-  zing
  %+  turn  ~(val by blocks.s)
  |=  b=blob
  ^-  (list ring)
  %+  weld
    ^-  (list ring)
    %+  murn  body.b
    |=  p=pole
    ^-  (unit ring)
    ?+  -.p  ~
      %caf  `n.p
      %csf  `n.p
    ==
  ^-  (list ring)
  ?+  -.fin.b  ~
    %jmf  ~[n.fin.b]
    %jsf  ~[n.fin.b]
  ==
=|  pre=(set bell)
=|  prn=(set bell)
=|  boot=(set bell)
|-
?~  cmds
  ::  mode 1: every ring of call.cole made hot after the last case
  ::
  =^  [pre=(set bell) prn=(set bell)]  ..poke
    ?.  =(1 mode)  [[pre prn] ..poke]
    =/  hl=(list (pair ring jets-comp-info))
      %+  turn  ~(tap in (silt ~(val by call.cole.jets.long-ska.state)))
      |=(r=ring [r hneed])
    =^  q  ..poke  (poke [%jets hl])
    =/  drop=@ud  ?.(?=([%drop *] q) 0 (lent p.q))
    ~&  [%t3 %jets (lent hl) ~(wyt by mono.cache.state) ~(wyt by nary.cache.state) drop]
    [[~(key by mono.cache.state) ~(key by nary.cache.state)] ..poke]
  =/  ks=(list bell)
    (skip ~(tap in ~(key by code.long-ska.state)) |=(k=bell (~(has in boot) k)))
  =|  nd=@ud
  =|  nc=@ud
  |-
  ?^  ks
    =/  r  (mule |.((poke [%dire i.ks &])))
    ?:  ?=(%| -.r)
      ~&  [%t3 %crash (mug i.ks)]
      $(ks t.ks, nc +(nc))
    =.  ..poke  +.p.r
    $(ks t.ks, nd +(nd))
  ~&  [%t3 %dire nd nc]
  =/  hot=(set ring)  ~(key by jets-hot.state)
  =/  mon=(list [bell straight])  ~(tap by mono.cache.state)
  =/  nar=(list [bell straight])  ~(tap by nary.cache.state)
  =/  all=(list [k=@ud b=bell s=straight])
    %+  weld
      (turn mon |=([b=bell s=straight] [1 b s]))
    (turn nar |=([b=bell s=straight] [0 b s]))
  =|  i=@ud
  |-
  ?~  all
    ~&  [%o3 %total (lent mon) (lent nar)]
    0
  =/  s=straight  s.i.all
  =/  r  (mule |.((optimize s)))
  =/  ok=@ud  ?:(?=(%| -.r) 0 1)
  ~&  ^-(* [%o3 %case i k.i.all n-args.s (mug b.i.all) (mug s) ok])
  ~&  ^-(* [%o3 %blk i (bs blocks.s)])
  =/  new=?
    ?:  =(1 k.i.all)  !(~(has in pre) b.i.all)
    !(~(has in prn) b.i.all)
  =/  rs=(list ring)  (rops s)
  =/  nhot=@ud  (lent (skim rs |=(x=ring (~(has in hot) x))))
  =/  cold
    |=  jh=jets-comp
    ^-  @ud
    ?.  &(new =(1 k.i.all) !=(0 nhot))  3
    =/  sc=(set bell)  -:(scc-of b.i.all calls.long-ska.state ~)
    =/  c
      %-  mule  |.
      (compile-unary b.i.all sc [code jets calls]:long-ska.state jh *comp-cache)
    ?:  ?=(%| -.c)  2
    ?:(=(s -<.p.c) 1 0)
  ~&  ^-(* [%t3 %flag i ?:(new 1 0) nhot (lent rs) (cold ~) (cold jets-hot.state)])
  $(all t.all, i +(i))
=^  p  ..poke  (poke ovo.i.cmds)
?.  &(=(%boot nam.i.cmds) =(0 mode))
  $(cmds t.cmds, boot ?:(=(%boot nam.i.cmds) ~(key by code.long-ska.state) boot))
=^  q  ..poke  (poke [%jets ~[[[/dec/one/k135 2] hneed]]])
=/  drop=@ud  ?.(?=([%drop *] q) 0 (lent p.q))
~&  [%t3 %jets 1 ~(wyt by mono.cache.state) ~(wyt by nary.cache.state) drop]
%=  $
  cmds  t.cmds
  pre   ~(key by mono.cache.state)
  prn   ~(key by nary.cache.state)
  boot  ~(key by code.long-ska.state)
==
