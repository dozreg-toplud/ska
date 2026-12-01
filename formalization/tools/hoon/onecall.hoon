::  onecall.hoon (track I9, 2026-12-01): is `GateRest8All.table`
::  (lemmas/Glue/UnaryGate8.lean) asked at a ONE-BELL callee with no self
::  call whose +inlined nomm holds a DIRECT CALL and no hint?
::  `callees` puts a callee of the key into the set `D` of the record when
::  it is called with no cell memo key, is not in the key's SCC and has no
::  nary.cache entry after +compile-scc-in on the key's SCC (a MISS, K11:
::  +inlined inlined it into the n-ary form, the whole-subject run compiles
::  it, +callee-compiled).  `table` then asks `CalleeHSDSw` of it, whose
::  one disjunct for a callee alone in its SCC that does not call itself
::  was `OneCalleeA`: `SixOk` of its nomm (no direct call, no hint) and the
::  plain run `runLC`.
::  Per %full poke, at the state +compile-unary sees inside the poke (after
::  +ska-poke and +scc-of), per key of the code table, per direct callee
::  of the key's nomm (under hints too) a line
::    [nam %key fol %hint-free ? %callee fol %memo kind %in-scc ?
::     %nary-before ? %miss ? %nary-after ? %scc-size n %self-call ?
::     %inl-calls n %inl-hint-free ?]
::  %nary-before: after +compile-scc-in; %nary-after: after +compile-unary
::  whole; %scc-size, %self-call: of the callee (sccs.cache after the run,
::  calls.long-ska); %inl-calls, %inl-hint-free: the direct calls and the
::  hints of the callee's entry of inl.cache after the run (the nomm its
::  n-ary compile ran on).  %witness: a miss, alone in its SCC, no self
::  call, compiled by the run, whose nomm holds a direct call.
::  Output onecall.txt (the first of the two evaluations of runhoon.sh).
::
=/  lp  |=(n=@ [6 [5 [0 3] [1 n]] [1 n] [9 2 [10 [3 [4 0 3]] [0 1]]]])
=/  cl  |=(n=@ [7 [[1 (lp n)] [0 1]] [9 2 [0 1]]])
=/  cn  |=(n=@ [7 [[1 (cl n)] [0 1]] [9 2 [0 1]]])
::  (cl n): a call of the loop (lp n); (cn n): a call of the arm (cl n),
::  not recursive, that calls the loop (hintcalls.hoon)
=/  cmds=(list [nam=@tas ovo=*])
  :~  [%oa [%full 5 (cn 31)]]
      [%ob [%full 5 [4 (cn 32)]]]
      [%oc [%full 5 [(cn 33) [0 1]]]]
      [%od [%full 5 [11 %bout (cn 34)]]]
      [%oe [%full 5 (cl 35)]]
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
::  the direct calls of a nomm, under hints too: [bell key]
=/  dcalls
  |=  n=*
  ^-  (list [b=* k=*])
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   =/  inf=*  +>+.n
         =/  r  (weld $(n +<.n) $(n +>-.n))
         ?@  inf  r
         [[+<.inf +>.inf] r]
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
    %11  ?@  +<.n  $(n +>-.n)
         (weld $(n +<+.n) $(n +>-.n))
    %12  (weld $(n +<.n) $(n +>.n))
    %mean  (weld $(n +<.n) $(n +>+<.n))
  ==
=/  check
  |=  [nam=@tas st=_state b=bell]
  ^-  @ud
  =^  sc=(set bell)  sccs.cache.st  (scc-of b calls.long-ska.st sccs.cache.st)
  =/  r1  (mule |.((compile-scc-in sc [code jets calls]:long-ska.st jets-hot.st cache.st)))
  ?:  ?=(%| -.r1)  ~&([nam %csi-crash fol.b] 0)
  =/  c1  cache.p.r1
  =/  r2  (mule |.((compile-unary b sc [code jets calls]:long-ska.st jets-hot.st cache.st)))
  ?:  ?=(%| -.r2)  ~&([nam %cu-crash fol.b] 0)
  =/  c2  cache.p.r2
  =/  sk=(list *)  (turn ~(tap in sc) |=(k=bell `*`k))
  =/  n1=(list *)  (turn ~(tap in ~(key by nary.c1)) |=(k=bell `*`k))
  =/  n2=(list *)  (turn ~(tap in ~(key by nary.c2)) |=(k=bell `*`k))
  =/  sl=(list [k=* v=(list *)])
    (turn ~(tap by sccs.c2) |=([k=bell v=(set bell)] [`*`k (turn ~(tap in v) |=(j=bell `*`j))]))
  =/  cl=(list [k=* v=(list *)])
    (turn ~(tap by calls.long-ska.st) |=([k=bell v=(set bell)] [`*`k (turn ~(tap in v) |=(j=bell `*`j))]))
  =/  il=(list [k=* v=*])  (turn ~(tap by inl.c2) |=([k=bell v=nomm] [`*`k `*`v]))
  =/  nm=*  `*`nomm:(~(got by code.long-ska.st) b)
  =/  ds  (dcalls nm)
  =|  w=@ud
  |-  ^-  @ud
  ?~  ds  w
  =/  c=*  b.i.ds
  =/  kind=@tas  ?@(k.i.ds %none ?@(+.k.i.ds %atom %cell))
  =/  ins=?  (lien sk |=(k=* =(k c)))
  =/  inb=?  (lien n1 |=(k=* =(k c)))
  =/  ina=?  (lien n2 |=(k=* =(k c)))
  =/  miss=?  &(!=(%cell kind) !ins !inb)
  =/  cs=(list *)  (zing (turn (skim sl |=([k=* v=(list *)] =(k c))) |=([k=* v=(list *)] v)))
  =/  self=?  (lien (skim cl |=([k=* v=(list *)] =(k c))) |=([k=* v=(list *)] (lien v |=(j=* =(j c)))))
  =/  inn=(list *)  (turn (skim il |=([k=* v=*] =(k c))) |=([k=* v=*] v))
  =/  ic=@ud  ?~(inn 0 (lent (dcalls i.inn)))
  =/  ih=?  ?~(inn & (noh i.inn))
  =/  wit=?  &(miss ina =(1 (lent cs)) !self ?=(^ inn) (gth ic 0))
  ~&  :*  nam  %key  fol.b  %hint-free  (noh nm)  %callee  ?@(c ~ +.c)  %memo  kind  %in-scc  ins
          %nary-before  inb  %miss  miss  %nary-after  ina  %scc-size  (lent cs)  %self-call  self
          %inl-calls  ic  %inl-hint-free  ih  %witness  wit
      ==
  $(ds t.ds, w ?:(wit +(w) w))
=/  sweep
  |=  [nam=@tas st=_state]
  ^-  @ud
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.st)
  =|  w=@ud
  |-  ^-  @ud
  ?~  ent  w
  $(ent t.ent, w (add w (check nam st b.i.ent)))
=|  tot=@ud
|-
?~  cmds
  ~&  [%total %witnesses tot %hot0 =(~ jets-hot.state)]
  0
=/  c  i.cmds
=/  r=@ud
  ?.  ?=([%full * ^] ovo.c)  0
  =/  st  state
  =/  sub=*  +<.ovo.c
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.st
    (ska-poke [&+sub +>.ovo.c] long-ska.st ~(key by jets-hot.st))
  (sweep nam.c st)
~&  [nam.c %swept r]
=^  p  ..poke  (poke ovo.c)
$(cmds t.cmds, tot (add tot r))
