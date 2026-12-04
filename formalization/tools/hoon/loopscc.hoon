::  loopscc.hoon (track I25, 2026-12-04, TEST ONLY): multi-bell SCCs poked member by member, for
::  the instrumented library of loopleaf.py (`RUNHOON_LIB=OUT/lib25.hoon runhoon.sh loopscc.hoon`).
::  Three SCCs of two mutually recursive gates: %a the two of hitscc.hoon; %h with a static hint
::  in one member and a dynamic hint in the other; %m with a `~|` (a `%mean` and its trap bell)
::  in one member.  Each is poked by `%full` through EACH member on a fresh state (`ev`, then
::  `od`: the SCC is compiled as a callee of the root, with the root in progress), then on the
::  state of the first poke the formula that calls both (a hit), and then at every key whose SCC
::  goes through the loop `+compile-scc-in` runs at the top (no bell in progress) from the cache
::  with the members dropped from nary, sure, inl (a forced miss at the state's table, as
::  hitone.hoon's %cold row: NOT a reached pair).  Every gate calls `dec`, whose trap is a loop
::  of its own (a one-bell SCC that calls itself), compiled inside a member's run.
=/  hc  ..ride
=/  aev
  =>  [s=*@ hc]
  !=
  =<  (ev s)
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  aod
  =>  [s=*@ hc]
  !=
  =<  (od s)
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  abo
  =>  [s=*@ hc]
  !=
  =<  [(od s) (ev +(s))]
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  hev
  =>  [s=*@ hc]
  !=
  =<  (ev s)
  |%
  ++  ev  |=(n=@ ~>(%i25s ?:(=(0 n) & (od (dec n)))))
  ++  od  |=(n=@ ~>(%i25d.[n] ?:(=(0 n) | (ev (dec n)))))
  --
=/  hod
  =>  [s=*@ hc]
  !=
  =<  (od s)
  |%
  ++  ev  |=(n=@ ~>(%i25s ?:(=(0 n) & (od (dec n)))))
  ++  od  |=(n=@ ~>(%i25d.[n] ?:(=(0 n) | (ev (dec n)))))
  --
=/  hbo
  =>  [s=*@ hc]
  !=
  =<  [(od s) (ev +(s))]
  |%
  ++  ev  |=(n=@ ~>(%i25s ?:(=(0 n) & (od (dec n)))))
  ++  od  |=(n=@ ~>(%i25d.[n] ?:(=(0 n) | (ev (dec n)))))
  --
=/  mev
  =>  [s=*@ hc]
  !=
  =<  (ev s)
  |%
  ++  ev  |=(n=@ ~|(%ev ?:(=(0 n) & (od (dec n)))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  mod
  =>  [s=*@ hc]
  !=
  =<  (od s)
  |%
  ++  ev  |=(n=@ ~|(%ev ?:(=(0 n) & (od (dec n)))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  mbo
  =>  [s=*@ hc]
  !=
  =<  [(od s) (ev +(s))]
  |%
  ++  ev  |=(n=@ ~|(%ev ?:(=(0 n) & (od (dec n)))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  cmds=(list [nam=@tas ev=^ od=^ bo=^])
  :~  [%a ;;(^ aev) ;;(^ aod) ;;(^ abo)]
      [%h ;;(^ hev) ;;(^ hod) ;;(^ hbo)]
      [%m ;;(^ mev) ;;(^ mod) ;;(^ mbo)]
  ==
=/  k0  ..poke
|-  ^-  @
?~  cmds  ~&([%i25 %done ~] 0)
=/  nam=@tas  nam.i.cmds
~&  [%case (cat 3 nam '-od')]
=/  r0  (poke:k0 [%full [5 hc] od.i.cmds])
~&  [%case (cat 3 nam '-ev')]
=/  r1  (poke:k0 [%full [5 hc] ev.i.cmds])
=/  k  +.r1
~&  [%case (cat 3 nam '-both')]
=/  r2  (poke:k [%full [5 hc] bo.i.cmds])
=.  k  +.r2
=/  st  state:k
=/  lon  long-ska.st
~&  [%case (cat 3 nam '-cold')]
=/  ks=(list bell)  ~(tap in ~(key by code.lon))
=/  n=@ud
  =|  n=@ud
  |-  ^-  @ud
  ?~  ks  n
  =/  b=bell  i.ks
  =/  q  (scc-of b calls.lon sccs.cache.st)
  =/  scc=(set bell)  -.q
  ?:  &(=(1 ~(wyt in scc)) !(~(has ju calls.lon) b b))  $(ks t.ks)
  =/  cold=comp-cache
    =/  l=(list bell)  ~(tap in scc)
    =/  c=comp-cache  cache.st(sccs +.q)
    |-  ^-  comp-cache
    ?~  l  c
    %=  $
      l  t.l
      c  %=  c
           nary  (~(del by nary.c) i.l)
           sure  (~(del by sure.c) i.l)
           inl   (~(del by inl.c) i.l)
         ==
    ==
  =/  r  (compile-scc-in scc [code jets calls]:lon jets-hot.st cold)
  $(ks t.ks, n +(n))
~&  [%i25 nam %cold-loops n]
$(cmds t.cmds)
