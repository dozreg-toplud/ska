::  Identify formulas of the ride analysis by mug: after the ride poke, for
::  each function in the final graph whose formula mug is in the argument,
::  print the mug, the area (first %spot of the body), the size of the
::  subject cape and the number of indirect calls in its nomm.
::
::    +ska!ride-he-fols ~[0x24e3.5129 0x5cde.2669]
::
/+  *nock-compilation
/+  hoot
/+  hoot-fol
::
:-  %say  |=  [* [fols=(list @ux) ~] ~]
=/  count-indirect
  |=  =nomm
  ^-  @
  ?-  nomm
    [^ *]    (add $(nomm -.nomm) $(nomm +.nomm))
    [%0 *]   0
    [%1 *]   0
    [%2 *]   :(add ?~(info.nomm 1 0) $(nomm p.nomm) $(nomm q.nomm))
    [%3 *]   $(nomm p.nomm)
    [%4 *]   $(nomm p.nomm)
    [%5 *]   (add $(nomm p.nomm) $(nomm q.nomm))
    [%6 *]   :(add $(nomm p.nomm) $(nomm q.nomm) $(nomm r.nomm))
    [%7 *]   (add $(nomm p.nomm) $(nomm q.nomm))
    [%10 *]  (add $(nomm q.p.nomm) $(nomm q.nomm))
    [%11 *]  ?@(p.nomm $(nomm q.nomm) (add $(nomm q.p.nomm) $(nomm q.nomm)))
    [%12 *]  (add $(nomm p.nomm) $(nomm q.nomm))
    [%mean *]  (add $(nomm p.nomm) $(nomm q.nomm))
  ==
=/  want=(set @ux)  (silt fols)
=|  =long-ska
=.  long-ska  +:(ska-poke [&+~ hoot-fol] long-ska)
=/  subject  ..ride:hoot
=/  formula=^
  =>  subject
  ;;  ^
  !=
  (ride %noun '42')
=^  res  long-ska  (ska-poke [&+subject formula] long-ska)
:-  %noun
%+  murn  ~(tap by graph.final.long-ska)
|=  [id=identity d=datum]
^-  (unit [@ux (unit spot) cape=@ indirect=@])
=/  m=@ux  (mug fol.id)
?.  (~(has in want) m)  ~
`[m area.d (cape-size ?@(more.id | cape.more.id)) (count-indirect nomm.d)]
