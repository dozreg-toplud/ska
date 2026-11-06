::  Correctness of the IR under the current shape strategy: for each formula
::  below (evaluated against ..ride:hoot), analyze it, compile every function
::  it reaches, run it as a pessimized call through the line interpreter with
::  the compiled functions as the cache, and compare the product with Nock's.
::  The formulas are chosen to exercise recursion and mutual recursion without
::  reaching the biggest SCC of hoot (the compiler's own +ut), which does not
::  fit the loom of a dojo event.
::
/+  *nock-compilation
/+  li=line-interpreter
/+  hoot
/+  hoot-fol
::
:-  %say  |=  *
:-  %noun
=/  subject  ..ride:hoot
=/  formulas=(list [name=@tas fol=^])
  =>  subject
  :~  [%scow-ud ;;(^ !=((scow %ud 1.234.567)))]
      [%scot-p ;;(^ !=((scot %p 1.337.133.713.371)))]
      [%dec-list ;;(^ !=((turn (gulf 1 20) dec)))]
      [%sort ;;(^ !=((sort ~[5 3 9 1 7 2 8] lth)))]
      [%map ;;(^ !=((~(got by (~(gas by *(map @ @)) ~[[1 2] [3 4] [5 6]])) 3)))]
      [%jam-cue ;;(^ !=((cue (jam [1 [2 3] "abc" ~]))))]
      [%rush ;;(^ !=((rush 'abc,de' (more com (star alf)))))]
      [%scan-dem ;;(^ !=((scan "4.200" dem)))]
      [%weld-flop ;;(^ !=((flop (weld "hello " "world"))))]
      [%mule ;;(^ !=((mule |.((add 2 3)))))]
  ==
::
=|  =long-ska
=.  long-ska  +:(ska-poke [&+~ hoot-fol] long-ska)
=/  results=(list [@tas ?])
  %+  turn  formulas
  |=  [name=@tas fol=^]
  ^-  [@tas ?]
  =^  [func=bell *]  long-ska  (ska-poke [&+subject fol] long-ska)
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
  =/  lon  [code jets calls]:long-ska
  =/  cache=comp-cache
    %-  ~(rep in reach)
    |=  [b=bell acc=comp-cache]
    ?:  (~(has by nary.acc) b)  acc
    =^  scc=(set bell)  sccs.acc  (scc-of b calls.long-ska sccs.acc)
    +:(compile-scc scc lon ~ acc)
  =/  expect=*  .*(subject fol)
  =/  got=(unit *)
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
  =/  ok=?  &(?=(^ got) =(expect u.got))
  ~&  [%shape-check name ok=ok functions=~(wyt in reach)]
  [name ok]
::
[%shape-check all=(levy results |=([* ok=?] ok)) results]
