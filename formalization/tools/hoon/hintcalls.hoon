::  hintcalls.hoon (track K11, README Gaps 19 (h), 2026-12-01): is the field
::  `calls` of GateRestH (lemmas/Glue/UnaryGate8.lean) true on the real
::  compiler?  At a HINTED key (its nomm has %11, %12 or %mean), `calls` is
::  HintCallsM at env.noRing: every direct call [%2 p q [~ b k]] of the
::  nomm, under hints too, is CallOk: (i) the call.cole entry of b is ~ (no
::  ring), (ii) at a key that is not a cell, +callee-need of b is read-only
::  at the cache that +compile-scc-in (the first step of +compile-unary)
::  leaves: b is in the key's SCC (map-local) or in nary.cache there.
::  Per %full poke, at the state +compile-unary sees inside the poke (after
::  +ska-poke and +scc-of) and per hinted key of the code table: each direct
::  callee with its key kind (%none %atom %cell), %scc, %nary (after
::  +compile-scc-in), %cole (its ring), %ok (the field at that call), and
::  +compile-unary run whole: %same (its cache = the one +compile-scc-in
::  left, i.e. the mono run compiled nothing) and the bells it added to
::  nary.cache.  Then the real poke.  Gates take the state as an argument.
::  A %call line is printed only where the field fails at that call.
::  Output hintcalls.txt (2026-12-01, 15 s; one line per print, the run of
::  runhoon.sh, which evaluates twice, cut to the first): 206 hinted keys, the field
::  holds at 198; it FAILS at 8: (1) a MISS at %hp %hq %hs %ht %hu (static,
::  dynamic, %12, %mean hint, and a call whose product is unused): the
::  callee (cn n) is not in nary.cache after +compile-scc-in (+inlined
::  inlined it into the n-ary form: no key, safe formula formula, alone in
::  its SCC, not recursive, small) and the mono run compiles it (%same |,
::  %added the callee); (2) a RING at %hm %hn (3 keys): the callee, an arm
::  of the core registered by %fast, has the call.cole entry [/mm 4] or
::  [/mm 5]; its need is read-only there (%nary &, %same &).
::
=/  lp  |=(n=@ [6 [5 [0 3] [1 n]] [1 n] [9 2 [10 [3 [4 0 3]] [0 1]]]])
=/  cl  |=(n=@ [7 [[1 (lp n)] [0 1]] [9 2 [0 1]]])
=/  cn  |=(n=@ [7 [[1 (cl n)] [0 1]] [9 2 [0 1]]])
=/  cs=*   [7 [[1 [4 0 3]] [0 1]] [9 2 [0 1]]]
=/  ma=*   [6 [3 [0 3]] [9 5 [10 [3 [0 7]] [0 1]]] [1 0]]
=/  mb=*   [6 [3 [0 3]] [9 4 [10 [3 [0 7]] [0 1]]] [1 1]]
=/  tmm=sock  [& [[ma mb] [1 2 3 4 5 6 0]]]
=/  memo=@  %memo
::  (cl n): a call of the loop (lp n) (recursive: neither the analysis nor
::  +inlined inlines it); (cn n): a call of the arm (cl n), not recursive,
::  that calls the loop: the analysis keeps the call (a %9 inside), +inlined
::  inlines it in the n-ary run; each case its own n (a fresh cache entry)
=/  cmds=(list [nam=@tas ovo=*])
  :~  [%ha [%full 5 [11 %bout (cl 5)]]]
      [%hb [%full 5 [11 %foo (cl 6)]]]
      [%hc [%full 5 [11 [%spot [1 0]] (cl 7)]]]
      [%hd [%full 5 [11 [%spot (cl 8)] [4 0 1]]]]
      [%he [%full 5 [12 [1 %ref] (cl 9)]]]
      [%hf [%full 5 [11 %bout cs]]]
      [%hg [%full 5 [11 %bout [7 (cl 10) [1 42]]]]]
      [%hi [%full 5 [11 [%mean [[1 [1 %leaf 120]] [0 1]]] (cl 11)]]]
      [%hj [%full 5 [11 %bout [11 [memo 1 0] (cl 12)]]]]
      [%hk [%full 5 [11 %bout [11 [memo 1 5 6] (cl 13)]]]]
      [%hl [%full 5 [11 %bout [cs (cl 14)]]]]
      [%hp [%full 5 [11 %bout (cn 15)]]]
      [%hq [%full 5 [11 [%spot [1 0]] (cn 16)]]]
      [%hs [%full 5 [12 [1 %ref] (cn 17)]]]
      [%ht [%full 5 [11 [%mean [[1 [1 %leaf 120]] [0 1]]] (cn 18)]]]
      [%hu [%full 5 [11 %bout [7 (cn 19) [1 42]]]]]
      [%hv [%full 5 [4 (cn 20)]]]
      [%hw [%full 5 [11 %bout [4 (cn 20)]]]]
      [%rf [%fast | ~[[/mm tmm]]]]
      [%hm [%full [[ma mb] [1 2 3 4 5 6 0]] [11 %bout [9 4 [0 1]]]]]
      [%hn [%full [[ma mb] [1 2 3 4 5 6 0]] [11 [%spot [1 0]] [9 5 [0 1]]]]]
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
::  the direct calls HintCallsM visits: [bell key]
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
  ^-  ?
  =^  sc=(set bell)  sccs.cache.st  (scc-of b calls.long-ska.st sccs.cache.st)
  =/  r1  (mule |.((compile-scc-in sc [code jets calls]:long-ska.st jets-hot.st cache.st)))
  ?:  ?=(%| -.r1)  ~&([nam %csi-crash fol.b] |)
  =/  c1  cache.p.r1
  =/  nk=(list *)  (turn ~(tap in ~(key by nary.c1)) |=(k=bell `*`k))
  =/  sk=(list *)  (turn ~(tap in sc) |=(k=bell `*`k))
  =/  cl=(list [k=* r=*])  (turn ~(tap by call.cole.jets.long-ska.st) |=([k=bell r=ring] [`*`k `*`r]))
  =/  ds  (dcalls `*`nomm:(~(got by code.long-ska.st) b))
  =/  all=?
    |-  ^-  ?
    ?~  ds  &
    =/  kind=@tas  ?@(k.i.ds %none ?@(+.k.i.ds %atom %cell))
    =/  ins=?  (lien sk |=(k=* =(k b.i.ds)))
    =/  inn=?  (lien nk |=(k=* =(k b.i.ds)))
    =/  rin=(list *)  (turn (skim cl |=([k=* r=*] =(k b.i.ds))) |=([k=* r=*] r))
    =/  ok=?  &(?=(~ rin) |(=(%cell kind) ins inn))
    ~?  !ok  [nam %call fol.b %callee ?@(b.i.ds ~ +.b.i.ds) %key kind %scc ins %nary inn %cole rin %ok ok]
    &(ok $(ds t.ds))
  =/  r2  (mule |.((compile-unary b sc [code jets calls]:long-ska.st jets-hot.st cache.st)))
  ?:  ?=(%| -.r2)  ~&([nam %cu-crash fol.b] |)
  =/  c2  cache.p.r2
  =/  added=(list *)
    %+  skip  (turn ~(tap in ~(key by nary.c2)) |=(k=bell `*`k))
    |=(k=* (lien nk |=(j=* =(j k))))
  ~&  [nam %key fol.b %all all %same =(c1 c2) %added (turn added |=(k=* ?@(k ~ +.k)))]
  all
=/  sweep
  |=  [nam=@tas st=_state]
  ^-  [@ud @ud]
  =/  ent=(list [b=bell e=code-entry])
    (skip ~(tap by code.long-ska.st) |=([b=bell e=code-entry] (noh `*`nomm.e)))
  =|  [n=@ud f=@ud]
  |-  ^-  [@ud @ud]
  ?~  ent  [n f]
  =/  ok=?  (check nam st b.i.ent)
  $(ent t.ent, n +(n), f ?:(ok f +(f)))
=|  tot=[n=@ud f=@ud]
|-
?~  cmds
  ~&  [%total %hinted-keys n.tot %failing f.tot %hot0 =(~ jets-hot.state)]
  0
=/  c  i.cmds
=/  r=[n=@ud f=@ud]
  ?.  ?=([%full * ^] ovo.c)  [0 0]
  =/  st  state
  =/  sub=*  +<.ovo.c
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.st
    (ska-poke [&+sub +>.ovo.c] long-ska.st ~(key by jets-hot.st))
  (sweep nam.c st)
~&  [nam.c %swept r]
=^  p  ..poke  (poke ovo.c)
$(cmds t.cmds, tot [(add n.tot n.r) (add f.tot f.r)])
