::  For candidate formulas over ..ride:hoot: how many functions each reaches,
::  how many of them are in the biggest SCC, and whether it reaches a function
::  whose compile does not fit the loom (by mug), without compiling anything.
::
/+  *nock-compilation
/+  hoot
/+  hoot-fol
::
=/  avoid=(set @ux)  (silt `(list @ux)`~[0x18dd.f2a5])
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
      [%ream ;;(^ !=((ream '42')))]
      [%ride ;;(^ !=((ride %noun '42')))]
  ==
::
=|  =long-ska
=.  long-ska  +:(ska-poke [&+~ hoot-fol] long-ska)
%+  turn  formulas
|=  [name=@tas fol=^]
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
=/  sccs=(map bell (set bell))
  %-  ~(rep in reach)
  |=  [b=bell acc=(map bell (set bell))]
  +:(scc-of b calls.long-ska acc)
=/  biggest=@ud
  %-  ~(rep in reach)
  |=  [b=bell acc=@ud]
  (max acc ~(wyt in (~(got by sccs) b)))
=/  bad=?
  %-  ~(any in reach)
  |=(b=bell (~(has in avoid) (mug b)))
[name functions=~(wyt in reach) biggest-scc=biggest reaches-avoided=bad]
