::  Correctness of the IR under the current shape strategy: compile every
::  function the ride poke's root reaches (as +shape-stats does), then run the
::  root as a pessimized call through the line interpreter, with the compiled
::  functions as its cache, and compare the product with Nock's.
::
/+  *nock-compilation
/+  li=line-interpreter
/+  hoot
/+  hoot-fol
::
:-  %say  |=  *
:-  %noun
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
::
=/  lon  [code jets calls]:long-ska
=/  cache=comp-cache
  ~>  %bout.[0 leaf+"compile all"]
  %-  ~(rep in reach)
  |=  [b=bell acc=comp-cache]
  ?:  (~(has by nary.acc) b)  acc
  =^  scc=(set bell)  sccs.acc  (scc-of b calls.long-ska sccs.acc)
  +:(compile-scc scc lon ~ acc)
::
=/  expect=*  .*(subject formula)
=/  got=(unit *)
  ~>  %bout.[0 leaf+"run ir"]
  %-  run:li
  :*  |+subject
      func
      (~(got by sccs.cache) func)
      *(jug bell bell)
      long-ska
      sccs.cache
      ~
      cache
  ==
::
=/  ok=?  &(?=(^ got) =(expect u.got))
~&  [%shape-check ok=ok]
[%shape-check ok=ok got=?~(got ~ `@ux`(mug u.got)) expect=`@ux`(mug expect)]
