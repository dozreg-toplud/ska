::  hitone.hoon (track I24, 2026-12-04, TEST ONLY): what the cache that `+compile-scc-in` returns
::  keeps, at every key of every REACHED state of a list of %full pokes, on a MISS: the parts of
::  `RK` (lemmas/Compiler/CompSccOfAnyDefs.lean) that the hypothesis `hrk` of `Glue.sccRet_one`
::  (the member's run of a one-bell SCC keeps `RK`) and the `%done` runs of the loop
::  (`LoopOwn.doneCall`, `QK` at the rest predicate) say of it.  The gate's own two puts (the
::  member into `nary` and `sure`) touch neither `sccs` nor `inl`, and a one-bell SCC is closed
::  by its own entry, so the fields of the returned cache are those of the cache of the run.
::  Unported, the pokes are the two of hitfields.hoon (hitscc.hoon's two mutually recursive gates,
::  then a formula that calls both); ported (`regport.py hitone.hoon OUT --set regsmall`), the
::  registered corpus, all on one state.
::  After each poke, at EVERY key `b` of the code table, with `scc` and `ca` what `+scc-of` gives
::  (the first kind of `UnaryRun` pair), a row %hot when a member misses in `nary.ca`, and a row
::  %cold from the cache with the members dropped from nary, sure, inl (a forced miss at the
::  state's table: NOT a reached pair, it shows the loop on an SCC the pokes left compiled):
::    %one     the SCC is one bell that does not call itself (the gate is the final pass alone)
::    %csi     the gate returns
::    %closed  every `nary` key of the returned cache has an `sccs` entry with all members in `nary`
::    %sccs    its `sccs` is the one it started with
::    %inl     every `inl` entry it started with is unchanged
::    %inln    every `inl` entry of it is what `+inlined` returns at its key from the returned
::             cache without that entry (`InlEnt` with the gate itself in the place of the model)
::    %dec     its `mono` is the one it started with
::    %agree   `nary` and `sure` of it have the same keys
::    %nm      the returned map has exactly the members as keys
::  Row: [%i24 case kind mug scc-size %one ? %csi ? %closed ? %sccs ? %inl ? %inln ? %dec ?
::        %agree ? %nm ?]; then per case [%i24 case %sum keys hits one-miss loop-miss bad].
=/  hc  ..ride
=/  fol1
  =>  [s=*@ hc]
  !=
  =<  (ev s)
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  fol2
  =>  [s=*@ hc]
  !=
  =<  [(od s) (ev +(s))]
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  cmds=(list [nam=@tas sub=* fol=^])
  ~[[%a [5 hc] ;;(^ fol1)] [%b [5 hc] ;;(^ fol2)]]
=/  k  ..poke
|-  ^-  @
?~  cmds  ~&([%i24 %done ~] 0)
=/  nam=@tas  nam.i.cmds
=/  r1  (poke:k [%full sub.i.cmds fol.i.cmds])
=.  k  +.r1
=/  st  state:k
=/  lon  long-ska.st
::  one row: the gate on `scc` from the cache `ca`; the product is "all fields hold"
=/  row
  |=  [kind=@tas b=bell scc=(set bell) ca=comp-cache]
  ^-  ?
  =/  one=?  &(=(1 ~(wyt in scc)) !(~(has ju calls.lon) b b))
  =/  r  (mule |.((compile-scc-in scc [code jets calls]:lon jets-hot.st ca)))
  ?:  ?=(%| -.r)
    ~&  [%i24 nam kind `@ux`(mug b) ~(wyt in scc) %one one %csi |]
    |
  =/  nm=(map bell straight)  -.p.r
  =/  ca1=comp-cache  +.p.r
  =/  closed=?
    %+  levy  ~(tap in ~(key by nary.ca1))
    |=  x=bell
    =/  s  (~(get by sccs.ca1) x)
    ?~  s  |
    (levy ~(tap in u.s) |=(m=bell (~(has by nary.ca1) m)))
  =/  inl=?  (levy ~(tap by inl.ca) |=([x=bell v=nomm] =(`v (~(get by inl.ca1) x))))
  =/  inln=?
    %+  levy  ~(tap by inl.ca1)
    |=  [x=bell v=nomm]
    =/  i  (mule |.((inlined x [code jets calls]:lon jets-hot.st ca1(inl (~(del by inl.ca1) x)))))
    ?.  ?=(%& -.i)  |
    =(v -.p.i)
  =/  sccs=?  =(sccs.ca1 sccs.ca)
  =/  dec=?  =(mono.ca1 mono.ca)
  =/  agree=?  =(~(key by nary.ca1) ~(key by sure.ca1))
  =/  nmk=?  =(~(key by nm) scc)
  ~&  :*  %i24  nam  kind  `@ux`(mug b)  ~(wyt in scc)
          %one  one  %csi  &  %closed  closed  %sccs  sccs  %inl  inl  %inln  inln
          %dec  dec  %agree  agree  %nm  nmk
      ==
  &(closed sccs inl inln dec agree nmk)
=/  ks=(list bell)  ~(tap in ~(key by code.lon))
=/  t=[hit=@ud one=@ud loop=@ud bad=@ud]  [0 0 0 0]
=/  d=[hit=@ud one=@ud loop=@ud bad=@ud]
  |-  ^+  t
  ?~  ks  t
  =/  b=bell  i.ks
  =/  q  (scc-of b calls.lon sccs.cache.st)
  =/  scc=(set bell)  -.q
  =/  ca=comp-cache  cache.st(sccs +.q)
  =/  ms=(list bell)  ~(tap in scc)
  =/  one=?  &(=(1 ~(wyt in scc)) !(~(has ju calls.lon) b b))
  =/  cold=comp-cache
    =/  l=(list bell)  ms
    =/  c=comp-cache  ca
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
  ?:  (levy ms ~(has by nary.ca))
    =/  ok=?  (row %cold b scc cold)
    $(ks t.ks, hit.t +(hit.t), bad.t ?:(ok bad.t +(bad.t)))
  =/  ok=?  (row %hot b scc ca)
  =.  bad.t  ?:(ok bad.t +(bad.t))
  ?:  one  $(ks t.ks, one.t +(one.t))
  $(ks t.ks, loop.t +(loop.t))
~&  [%i24 nam %sum %keys ~(wyt by code.lon) %hits hit.d %one-miss one.d %loop-miss loop.d %bad bad.d]
$(cmds t.cmds)
