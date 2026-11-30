::  dirokdump.hoon (track K, README Gaps 19 (h)): is the field
::  `dir : DirOk e.nomm` of `GateRest8All` (lemmas/Glue/UnaryGate8.lean) true
::  at every reached hint-free key?  `DirOk` (lemmas/Compiler/CompRunRClass.lean)
::  excludes a direct call with a memo key `[%2 p q [~ b [~ k]]]` and `%10`
::  at axis 0; `noHint` (lemmas/Ska/CompHintArms.lean) excludes only %11, %12
::  and %mean.  The pokes of hotempty.hoon (every one admitted by Reach,
::  jets-hot stays ~) and 16 more: `~+` with a constant hint (the analysis
::  turns `[11 [%memo h] f]` with h safe and known into the memo-keyed call
::  `[%2 [%0 1] [%1 f] [~ b [~ k]]]`, +fol-loop), %10 at axis 0, %dire,
::  %jets.  After each poke: the code entries, the hint-free ones, and
::  every hint-free entry that breaks DirOk (line [%bad ..]).  At the end,
::  per such key, +compile-unary on the final state and whether its straight
::  holds %cam / %csm (the memo call ops the models callDM / callDMR lack).
::  Also per poke: the hinted entries with a memo-keyed call (%hinted-memo);
::  at the end, whether the key's nary.cache entry (the n-ary compile, mono
::  |) holds %cam / %csm (%none: no entry).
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
=/  fmg=*
  !=
  =>  ~
  =<  (f 3)
  |%
  ++  f  |=(a=@ ~+([a a]))
  --
=/  fmk=*
  !=
  =>  ~
  =<  b
  ~%  %mk  ~  ~
  |%
  ++  a  |=(x=* ~+([x 1]))
  ++  b  [(a 4) ~+((a 5))]
  --
=/  tmm=sock  [& [[ma mb] [1 2 3 4 5 6 0]]]
=/  tmc=sock  [& [[mc mb] [1 2 3 4 5 6 0]]]
=/  cand=(set ring)  (silt `(list ring)`~[[/mm 4] [/mm 5] [/mc 4] [/mc 5]])
=/  cmds=(list $%([%f s=* f=*] [%d k=@ m=?] [%a r=? p=(list [path sock])] [%j k=@]))
  :~  [%j 0]
      [%f 0 fk]
      [%j 0]
      [%f 0 [4 0 1]]
      [%f 0 fc]
      [%f [0 [fid [fw fm2]]] [0 0]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a | ~[[/mm tmm]]]
      [%j 0]
      [%j 0]
      [%f 7 dec]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%d 0 &]
      [%d 1 |]
      [%f 0 fc]
      [%j 0]
      [%f [0 [fid [fw fm2]]] fid]
      [%f [even [5 0]] [9 2 0 1]]
      [%a & ~[[/mm tmm]]]
      [%d 2 &]
      [%j 0]
      [%f [[ma mb] [9 8 7 0]] [9 5 [0 1]]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%f 9 [6 [5 [0 1] 1 0] [1 0] 0 0]]
      [%j 0]
      [%d 3 |]
      [%f 3 [11 1.886.217.588 [1 0]]]
      [%a | ~[[/mc tmc]]]
      [%d 5 &]
      [%j 0]
      [%f [0 [fw fm2]] [2 [0 1] 0 2]]
      [%d 4 &]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a & ~]
      [%a | ~[[/mm tmm]]]
      [%d 6 |]
      [%j 0]
      [%j 0]
      [%f 0 fc]
      [%a | ~[[/mc tmc]]]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%j 0]
      ::  added (track K, DirOk): ~+ (%memo with a constant hint), at the
      ::  top, under %4, in a cons, in a %6 branch, in a gate, in a core arm
      [%f 5 [11 [1.869.440.365 1 0] [4 0 1]]]
      [%f 5 [4 [11 [1.869.440.365 1 0] [4 0 1]]]]
      [%f 5 [[11 [1.869.440.365 1 7] [4 0 1]] [0 1]]]
      [%f 5 [6 [5 [0 1] 1 5] [11 [1.869.440.365 1 0] [0 1]] [1 0]]]
      [%f 0 fmg]
      [%f 0 fmk]
      [%j 0]
      [%f 5 [11 [1.869.440.365 0 1] [4 0 1]]]
      ::  %10 at axis 0 (ten0dump.hoon)
      [%f 0 [10 [0 [0 1]] [0 1]]]
      [%f 0 [6 [1 0] [0 1] [10 [0 [0 1]] [0 1]]]]
      [%f 0 [6 [1 1] [0 1] [10 [0 [0 1]] [0 1]]]]
      [%d 7 &]
      [%d 8 |]
      [%j 0]
  ==
=/  noh
  |=  n=*
  ^-  ?
  ?@  n  &
  ?^  -.n  &($(n -.n) $(n +.n))
  ?+  -.n  &
    %2   &($(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   &($(n +<.n) $(n +>.n))
    %6   &($(n +<.n) $(n +>-.n) $(n +>+.n))
    %7   &($(n +<.n) $(n +>.n))
    %10  &($(n +<+.n) $(n +>.n))
    %11  |
    %12  |
    %mean  |
  ==
=/  dirok
  |=  n=*
  ^-  ?
  ?@  n  |
  ?^  -.n  &($(n -.n) $(n +.n))
  ?+  -.n  |
    %0   &
    %1   &
    %2   =/  inf=*  +>+.n
         ?&  $(n +<.n)  $(n +>-.n)
             ?|  ?=(@ inf)  =(0 +>.inf)  ==
         ==
    %3   $(n +.n)
    %4   $(n +.n)
    %5   &($(n +<.n) $(n +>.n))
    %6   &($(n +<.n) $(n +>-.n) $(n +>+.n))
    %7   &($(n +<.n) $(n +>.n))
    %10  &(!=(0 +<-.n) $(n +<+.n) $(n +>.n))
  ==
=/  memk
  |=  n=*
  ^-  ?
  ?@  n  |
  ?^  -.n  |($(n -.n) $(n +.n))
  ?+  -.n  |
    %2   =/  inf=*  +>+.n
         ?|  $(n +<.n)  $(n +>-.n)  &(?=(^ inf) !=(0 +>.inf))  ==
    %3   $(n +.n)
    %4   $(n +.n)
    %5   |($(n +<.n) $(n +>.n))
    %6   |($(n +<.n) $(n +>-.n) $(n +>+.n))
    %7   |($(n +<.n) $(n +>.n))
    %10  |($(n +<+.n) $(n +>.n))
    %11  ?@  +<.n  $(n +>-.n)
         |($(n +<+.n) $(n +>-.n))
    %12  |($(n +<.n) $(n +>.n))
    %mean  |($(n +<.n) $(n +>+<.n))
  ==
=/  hasop
  |=  [t=@ n=*]
  ^-  ?
  ?@  n  |
  ?:  =(t -.n)  &
  |($(n -.n) $(n +.n))
=|  n=@ud
=|  bad=(set bell)
|-
?~  cmds
  ::  the end: +compile-unary at each bad key of the final state
  =/  bl=(list bell)  ~(tap in bad)
  ~&  [%bad-keys (lent bl)]
  |-
  ?~  bl  0
  =/  b=bell  i.bl
  ?.  (~(has by code.long-ska.state) b)  $(bl t.bl)
  =/  sc  (scc-of b calls.long-ska.state sccs.cache.state)
  =/  r  (mule |.((compile-unary b -.sc [code jets calls]:long-ska.state jets-hot.state cache.state)))
  ?:  ?=(%| -.r)  ~&  [%cu fol.b %crashed]  $(bl t.bl)
  =/  st=*  -<.p.r
  =/  ny  (~(get by nary.cache.state) b)
  =/  nyc=?(%none ?)  ?~(ny %none (hasop %cam `*`u.ny))
  =/  nys=?(%none ?)  ?~(ny %none (hasop %csm `*`u.ny))
  ~&  [%cu fol.b %ok %cam (hasop %cam st) %csm (hasop %csm st) %hot jets-hot.state %nary-cam nyc %nary-csm nys]
  $(bl t.bl)
=/  c  i.cmds
=/  ovo=*
  ?-    -.c
      %f  [%full s.c ;;(^ f.c)]
      %a  [%fast r.c p.c]
      %d
    =/  ks=(list bell)  ~(tap in ~(key by code.long-ska.state))
    [%dire (snag (mod k.c (lent ks)) ks) m.c]
  ::
      %j
    =/  l=long-ska  +:(ska-cole-settle long-ska.state (~(uni in cand) ~(key by jets-hot.state)))
    =/  rs=(list ring)  ~(tap in (silt (turn ~(tap by call.cole.jets.l) tail)))
    =/  nd=need-ordered  ?:(=(3 k.c) [[%none ~] %this ~] [%this ~])
    =/  rs2=(list ring)
      ?:  =(0 k.c)  ~
      ?:  &(=(2 k.c) ?=(^ rs))  t.rs
      rs
    [%jets (turn rs2 |=(r=ring [r nd]))]
  ==
=^  p  ..poke  (poke ovo)
=/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.state)
=/  hf=(list [b=bell e=code-entry])  (skim ent |=([b=bell e=code-entry] (noh `*`nomm.e)))
=/  br=(list [b=bell e=code-entry])  (skip hf |=([b=bell e=code-entry] (dirok `*`nomm.e)))
=/  hm=@ud  (lent (skim ent |=([b=bell e=code-entry] &(!(noh `*`nomm.e) (memk `*`nomm.e)))))
~&  [%p n -.c %entries (lent ent) %hintfree (lent hf) %bad (lent br) %hinted-memo hm %hot0 =(~ jets-hot.state)]
=/  new=(list [b=bell e=code-entry])  (skip br |=([b=bell e=code-entry] (~(has in bad) b)))
~?  ?=(^ new)  [%bad n (turn new |=([b=bell e=code-entry] [fol.b nomm.e]))]
$(cmds t.cmds, n +(n), bad (~(gas in bad) (turn br head)))
