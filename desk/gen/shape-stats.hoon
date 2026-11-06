::  Subject shape statistics of the +ride graph: compile every function the
::  ride poke's root reaches, one SCC at a time through the shared cache, and
::  produce one line per function, to be written to a file with
::
::    .shape-x/txt +ska!shape-stats
::
::  Columns:
::
::    mug scc-size n-args wholes depth blocks ops cons pessimized shape
::
::  wholes: number of %both nodes of the shape (a whole passed next to its
::  parts); depth: depth of the shape tree; cons: %con ops emitted (callee
::  arguments and products built from parts); pessimized: 1 when the shape is
::  not the one the function's code computes against the final shapes of its
::  callees (+run-shape), i.e. when +compile-scc-in coerced the function to a
::  widened shape.  The shape encoding: n none, t this, (h,t) cell, b(h,t) both.
::
::  No jets are registered, so every callee is compiled, as a pessimistic
::  caller would see it.
::
/+  *nock-compilation
/+  hoot
/+  hoot-fol
::
::  Compile only the functions that reach no SCC bigger than .max-scc members
::  (0: everything), since the biggest SCC does not fit the loom of a dojo
::  event.
::
=/  max-scc=@ud  60
::  Functions (by mug) excluded like a big SCC: they and what reaches them
::  are not compiled.  A function whose compile exhausts the loom goes here.
::
=/  skip=(set @ux)  (silt `(list @ux)`~[0x18dd.f2a5])
::
:-  %say  |=  *
:-  %txt
=|  =long-ska
=.  long-ska
  ~>  %bout.[0 leaf+"boot poke"]
  +:(ska-poke [&+~ hoot-fol] long-ska)
=/  subject  ..ride:hoot
=/  formula=^
  =>  subject
  ;;  ^
  !=
  (ride %noun '42')
::
=^  [func=bell *]  long-ska
  ~>  %bout.[0 leaf+"ride poke"]
  (ska-poke [&+subject formula] long-ska)
::  functions reachable from the root
::
=/  reach=(set bell)
  =/  q=(list bell)  ~[func]
  =|  out=(set bell)
  |-  ^+  out
  ?~  q  out
  ?:  (~(has in out) i.q)  $(q t.q)
  %=  $
    q    (weld ~(tap in (~(gut by calls.long-ska) i.q ~)) t.q)
    out  (~(put in out) i.q)
  ==
::  the SCCs of the reached functions, and the functions reaching a big one
::
=/  sccs=(map bell (set bell))
  %-  ~(rep in reach)
  |=  [b=bell acc=(map bell (set bell))]
  +:(scc-of b calls.long-ska acc)
=/  big=(set bell)
  %-  ~(rep in reach)
  |=  [b=bell acc=(set bell)]
  ?:  (~(has in skip) (mug b))  (~(put in acc) b)
  ?:  =(0 max-scc)  acc
  ?.  (gth ~(wyt in (~(got by sccs) b)) max-scc)  acc
  (~(put in acc) b)
=/  tainted=(set bell)
  =/  q=(list bell)  ~(tap in big)
  =/  rev=(jug bell bell)
    %-  ~(rep in reach)
    |=  [b=bell acc=(jug bell bell)]
    %-  ~(rep in (~(gut by calls.long-ska) b ~))
    |=  [c=bell acc=_acc]
    (~(put ju acc) c b)
  =|  out=(set bell)
  |-  ^+  out
  ?~  q  out
  ?:  (~(has in out) i.q)  $(q t.q)
  $(q (weld ~(tap in (~(get ju rev) i.q)) t.q), out (~(put in out) i.q))
=.  reach  (~(dif in reach) tainted)
~&  [%shape-reach reach=~(wyt in reach) excluded=~(wyt in tainted) big=~(wyt in big)]
::  every SCC once: the cache carries the compiled functions and the SCCs
::
=/  lon  [code jets calls]:long-ska
=/  cache=comp-cache
  ~>  %bout.[0 leaf+"compile all"]
  %-  ~(rep in reach)
  |=  [b=bell acc=comp-cache]
  ?:  (~(has by nary.acc) b)  acc
  =^  scc=(set bell)  sccs.acc  (scc-of b calls.long-ska sccs.acc)
  ~>  %bout.[0 leaf+"scc {(scow %ud ~(wyt in scc))} {(scow %ux (mug scc))}"]
  +:(compile-scc scc lon ~ acc)
::
=/  enc
  |=  n=need-ordered
  ^-  tape
  =*  enc  .
  ?-  -.n
    %none  "n"
    %this  "t"
    %both  :(weld "b(" (enc h.n) "," (enc t.n) ")")
    ^      :(weld "(" (enc -.n) "," (enc +.n) ")")
  ==
::
=/  wholes
  |=  n=need-ordered
  ^-  @ud
  ?-  -.n
    %none  0
    %this  0
    %both  +((add $(n h.n) $(n t.n)))
    ^      (add $(n -.n) $(n +.n))
  ==
::
=/  depth
  |=  n=need-ordered
  ^-  @ud
  ?-  -.n
    %none  0
    %this  0
    %both  +((max $(n h.n) $(n t.n)))
    ^      +((max $(n -.n) $(n +.n)))
  ==
::
=/  bells=(list bell)
  (sort ~(tap in reach) |=([a=bell b=bell] (lth (mug a) (mug b))))
::
=/  rows=(list tape)
  ~>  %bout.[0 leaf+"self shapes"]
  %+  turn  bells
  |=  b=bell
  ^-  tape
  ?>  ?=(^ less.b)
  =/  s=straight  (~(got by nary.cache) b)
  =/  scc=(set bell)  (~(got by sccs.cache) b)
  =/  [blocks=@ud ops=@ud cons=@ud]
    %-  ~(rep by blocks.s)
    |=  [[* =blob] acc=[blocks=@ud ops=@ud cons=@ud]]
    :+  +(blocks.acc)
      (add ops.acc (lent body.blob))
    (add cons.acc (lent (skim body.blob |=(p=pole ?=(%con -.p)))))
  ::  the shape the code computes against the final shapes of its callees
  ::
  =/  self=need-ordered
    =/  gen=line-short  *line-short
    =.  cache.gen  cache
    =/  =nomm  nomm:(~(got by code.long-ska) b)
    =/  l=laze
      -:(~(run-shape (comp scc lon ~ nary.cache b) gen) nomm [%done ~])
    (laze-collapse l cape.less.b)
  ::
  ;:  weld
    (scow %ux (mug b))  " "
    (scow %ud ~(wyt in scc))  " "
    (scow %ud n-args.s)  " "
    (scow %ud (wholes need.s))  " "
    (scow %ud (depth need.s))  " "
    (scow %ud blocks)  " "
    (scow %ud ops)  " "
    (scow %ud cons)  " "
    ?:(=(self need.s) "0" "1")  " "
    (enc need.s)
  ==
::
=/  scc-set=(set (set bell))
  %-  ~(rep in reach)
  |=  [b=bell acc=(set (set bell))]
  (~(put in acc) (~(got by sccs.cache) b))
::
::  calls passing a number of arguments other than the callee takes
::
=/  arity-bad=@ud
  %-  ~(rep in reach)
  |=  [b=bell acc=@ud]
  =/  s=straight  (~(got by nary.cache) b)
  %-  ~(rep by blocks.s)
  |=  [[* =blob] acc=_acc]
  =/  check
    |=  [a=bell v=(list @uvre) acc=@ud]
    ^-  @ud
    ?~  t=(~(get by nary.cache) a)  +(acc)
    ?:  =((lent v) n-args.u.t)  acc
    +(acc)
  =.  acc
    ?+  -.fin.blob  acc
      %jmp  (check a.fin.blob v.fin.blob acc)
      %jmf  (check a.fin.blob v.fin.blob acc)
    ==
  %+  roll  body.blob
  |=  [op=pole acc=_acc]
  ?+  -.op  acc
    %cal  (check a.op v.op acc)
    %caf  (check a.op v.op acc)
    %cam  (check a.op v.op acc)
  ==
::
~&  [%shape-stats functions=(lent rows) sccs=~(wyt in scc-set) arity-bad=arity-bad]
%+  turn  rows
|=  t=tape
(crip t)
