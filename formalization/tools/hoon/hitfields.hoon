::  hitfields.hoon (track I23, 2026-12-04, LEDGER 10.3 F11, TEST ONLY): the fields of the gate
::  record `GateRest8` / `GateRestH` (lemmas/Glue/UnaryGate8.lean) that execution can state, at
::  the pair of hitscc.hoon and at every other key of the same REACHED states, HIT or MISS.
::  Case %a: the one %full poke of hitscc.hoon (two mutually recursive gates `ev` / `od`).
::  Case %b: that poke, then a second %full poke on the same subject whose formula calls both
::  gates again (the code table grows between the compile of the SCC and the hit).
::  After each poke, at EVERY key `b` of the code table, with `scc` and `ca` what `+scc-of`
::  gives (the `UnaryRun` pair), `r = (compile-scc-in scc .. ca)` (the field `csi`):
::    %hit     every member of `scc` has a `nary.ca` entry (the test of +compile-scc-in)
::    %agree   `nary` and `sure` of the returned cache have the same keys            (`agree`)
::    %closed  every `nary` key of it has an `sccs` entry with all members in `nary` (`rest`)
::    %sccs    its `sccs` is the one it started with                                 (`rest`)
::    %inl     every `inl` entry it started with is unchanged                        (`rest`)
::    %dec     its `mono` is the one it started with                                 (`dec`)
::    %nm      the returned map has exactly the members as keys                      (`nmDec`, and
::             the reading `loc` of `callees` for a member)
::    %cal     the direct callees (`%2` with info) of the key's TABLE nomm, the one the mono run
::             compiles: [all cell-key in-scc out-nary out-sccs none], where, of those with a
::             key that is no cell (`keyBells` / `hintKeyBells`): `in-scc` a member (read from
::             the returned map), `out-nary` outside with a `nary` and a `sure` entry in the
::             returned cache (the first case of `AnyCalleeH`), `out-sccs` outside with no
::             `nary` entry and an `sccs` entry (its second case), `none` neither  (`callees`)
::    %same    the need of every member in the returned map, and its `sure` entry, equal those
::             of a COLD compile of the SCC at this state's table (the cache without the
::             members in nary, sure, inl): at a hit the entries are older than the state, and
::             `agree` / `callees` at the table's witnesses say they are the table's
::    %un      +compile-unary on the pair returns, [from the state's cache, equal to the one
::             from the cold cache]: the consequence of the record (`cuG_run`)
::    %hint    the table nomm holds a %11, %12 or %mean (the record is `GateRestH`)
::  Row: [%i23 case poke mug scc-size %hit ? %mono ? %hint ? %csi ? %agree ? %closed ? %sccs ?
::        %inl ? %dec ? %nm ? %cal [..] %same ? %un [? ?]]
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
=/  subs
  |=  n=nomm
  ^-  (list nomm)
  =|  out=(list nomm)
  |-  ^-  (list nomm)
  =.  out  [n out]
  ?-    n
      [^ *]      $(n +.n, out $(n -.n))
      [%0 *]     out
      [%1 *]     out
      [%2 *]     $(n q.n, out $(n p.n))
      [%3 *]     $(n p.n)
      [%4 *]     $(n p.n)
      [%5 *]     $(n q.n, out $(n p.n))
      [%6 *]     $(n r.n, out $(n q.n, out $(n p.n)))
      [%7 *]     $(n q.n, out $(n p.n))
      [%10 *]    $(n q.n, out $(n q.p.n))
      [%11 *]    ?@  p.n  $(n q.n)
                 $(n q.n, out $(n q.p.n))
      [%12 *]    $(n q.n, out $(n p.n))
      [%mean *]  $(n q.n, out $(n p.n))
  ==
::  the direct callees of a nomm, each with "its memo key is a cell"
=/  dirs
  |=  n=nomm
  ^-  (list [b=bell kc=?])
  =/  l=(list nomm)  (subs n)
  =|  out=(list [b=bell kc=?])
  |-  ^-  (list [b=bell kc=?])
  ?~  l  out
  ?:  ?=([%2 * * ~ *] i.l)
    $(l t.l, out [[b.u.info.i.l ?=([~ ^] k.u.info.i.l)] out])
  $(l t.l)
=/  hinted
  |=  n=nomm
  ^-  ?
  (lien (subs n) |=(m=nomm ?=([?(%11 %12 %mean) *] m)))
=/  k0  ..poke
=/  cases=(list [nam=@tas fols=(list *)])
  ~[[%a ~[fol1]] [%b ~[fol1 fol2]]]
|-  ^-  @
?~  cases  ~&([%i23 %done ~] 0)
=/  nam=@tas  nam.i.cases
=/  fols=(list *)  fols.i.cases
=/  k  k0
=/  n=@ud  0
|-  ^-  @
?~  fols  ^$(cases t.cases)
=/  r1  (poke:k [%full [5 hc] i.fols])
=.  k  +.r1
=/  st  state:k
=/  lon  long-ska.st
~&  :*  %i23  nam  n  %state  %keys  ~(wyt by code.lon)  %nary  ~(wyt by nary.cache.st)
        %mono  ~(wyt by mono.cache.st)  %hot-nil  =(~ jets-hot.st)
    ==
=/  ks=(list bell)  ~(tap in ~(key by code.lon))
=/  d=@
  |-  ^-  @
  ?~  ks  0
  =/  b=bell  i.ks
  =/  q  (scc-of b calls.lon sccs.cache.st)
  =/  scc=(set bell)  -.q
  =/  ca=comp-cache  cache.st(sccs +.q)
  =/  ms=(list bell)  ~(tap in scc)
  =/  hit=?  (levy ms ~(has by nary.ca))
  =/  r  (mule |.((compile-scc-in scc [code jets calls]:lon jets-hot.st ca)))
  ?:  ?=(%| -.r)
    ~&  [%i23 nam n `@ux`(mug b) ~(wyt in scc) %hit hit %csi |]
    $(ks t.ks)
  =/  nm=(map bell straight)  -.p.r
  =/  ca1=comp-cache  +.p.r
  ::  the cold cache: the members dropped from nary, sure, inl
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
  =/  rc  (mule |.((compile-scc-in scc [code jets calls]:lon jets-hot.st cold)))
  =/  same=?
    ?.  ?=(%& -.rc)  |
    =/  nmc=(map bell straight)  -.p.rc
    =/  cac=comp-cache  +.p.rc
    %+  levy  ms
    |=  m=bell
    =/  a  (~(get by nm) m)
    =/  c  (~(get by nmc) m)
    ?&  ?=(^ a)
        ?=(^ c)
        =(need.u.a need.u.c)
        =((~(get by sure.ca1) m) (~(get by sure.cac) m))
    ==
  =/  nom=nomm  nomm:(~(got by code.lon) b)
  =/  ds=(list [b=bell kc=?])  (dirs nom)
  =/  cal=[all=@ud cell=@ud ins=@ud nar=@ud scs=@ud non=@ud]
    =|  t=[all=@ud cell=@ud ins=@ud nar=@ud scs=@ud non=@ud]
    |-  ^+  t
    ?~  ds  t
    =.  all.t  +(all.t)
    ?:  kc.i.ds  $(ds t.ds, cell.t +(cell.t))
    ?:  (~(has in scc) b.i.ds)
      ?:  (~(has by nm) b.i.ds)  $(ds t.ds, ins.t +(ins.t))
      $(ds t.ds, non.t +(non.t))
    ?:  &((~(has by nary.ca1) b.i.ds) (~(has by sure.ca1) b.i.ds))
      $(ds t.ds, nar.t +(nar.t))
    ?:  &(!(~(has by nary.ca1) b.i.ds) (~(has by sccs.ca1) b.i.ds))
      $(ds t.ds, scs.t +(scs.t))
    $(ds t.ds, non.t +(non.t))
  =/  u1  (mule |.((compile-unary b scc [code jets calls]:lon jets-hot.st ca)))
  =/  u2  (mule |.((compile-unary b scc [code jets calls]:lon jets-hot.st cold)))
  =/  ueq=?
    ?.  &(?=(%& -.u1) ?=(%& -.u2))  |
    =(-<.p.u1 -<.p.u2)
  ~&  :*  %i23  nam  n  `@ux`(mug b)  ~(wyt in scc)
          %hit  hit
          %mono  (~(has by mono.ca) b)
          %hint  (hinted nom)
          %csi  &
          %agree  =(~(key by nary.ca1) ~(key by sure.ca1))
          %closed
        %+  levy  ~(tap in ~(key by nary.ca1))
        |=  x=bell
        =/  s  (~(get by sccs.ca1) x)
        ?~  s  |
        (levy ~(tap in u.s) |=(m=bell (~(has by nary.ca1) m)))
          %sccs  =(sccs.ca1 sccs.ca)
          %inl  (levy ~(tap by inl.ca) |=([x=bell v=nomm] =(`v (~(get by inl.ca1) x))))
          %dec  =(mono.ca1 mono.ca)
          %nm  =(~(key by nm) scc)
          %cal  cal
          %same  same
          %un  [?=(%& -.u1) ueq]
      ==
  $(ks t.ks)
$(fols t.fols, n +(n))
