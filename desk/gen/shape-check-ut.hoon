::  Correctness of the IR under the current shape strategy on the biggest
::  SCC of hoot (+ut, 250 members): formulas that reach it but not the +plus
::  instance whose compile does not fit the loom (+shape-reach tells), each
::  analyzed, compiled with every function it reaches, run as a pessimized
::  call through the line interpreter and compared with Nock.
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
  :~  [%mint ;;(^ !=((~(mint ut %noun) %noun [%sand %ud 42])))]
      [%mint-add ;;(^ !=((~(mint ut %noun) %noun [%cnls [%wing ~[%add]] [%sand %ud 1] [%sand %ud 2]])))]
      [%play ;;(^ !=((~(play ut %noun) [%sand %ud 42])))]
      [%nest ;;(^ !=((~(nest ut [%atom %ud ~]) | %noun)))]
      [%slap ;;(^ !=((slap !>(~) [%sand %ud 42])))]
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
  ~&  [%shape-check-ut name ok=ok functions=~(wyt in reach)]
  [name ok]
::
[%shape-check-ut all=(levy results |=([* ok=?] ok)) results]
