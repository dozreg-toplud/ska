::  The ride analysis with quality metrics: the boot poke (hoot itself) and
::  the ride poke, each timed with %bout, each followed by the number of
::  functions and of indirect calls ([%2 p q ~] in a nomm) in the saved
::  code. The analysis prints its own statistics (+ska-callgraph).
::
/+  *nock-compilation
/+  hoot
/+  hoot-fol
::
:-  %say  |=  *
=/  count-2
  |=  =nomm
  ^-  [direct=@ indirect=@]
  =/  two
    |=  [a=[d=@ i=@] b=[d=@ i=@]]
    ^-  [direct=@ indirect=@]
    [(add d.a d.b) (add i.a i.b)]
  ?-  nomm
    [^ *]    (two $(nomm -.nomm) $(nomm +.nomm))
    [%0 *]   [0 0]
    [%1 *]   [0 0]
    [%2 *]   =/  a  (two $(nomm p.nomm) $(nomm q.nomm))
             ?~(info.nomm [direct.a +(indirect.a)] [+(direct.a) indirect.a])
    [%3 *]   $(nomm p.nomm)
    [%4 *]   $(nomm p.nomm)
    [%5 *]   (two $(nomm p.nomm) $(nomm q.nomm))
    [%6 *]   (two $(nomm p.nomm) (two $(nomm q.nomm) $(nomm r.nomm)))
    [%7 *]   (two $(nomm p.nomm) $(nomm q.nomm))
    [%10 *]  (two $(nomm q.p.nomm) $(nomm q.nomm))
    [%11 *]  ?@(p.nomm $(nomm q.nomm) (two $(nomm q.p.nomm) $(nomm q.nomm)))
    [%12 *]  (two $(nomm p.nomm) $(nomm q.nomm))
    [%mean *]  (two $(nomm p.nomm) $(nomm q.nomm))
  ==
=/  metrics
  |=  lon=long-ska
  ^-  [functions=@ direct=@ indirect=@ with-indirect=@]
  %-  ~(rep by code.lon)
  |=  [[* en=code-entry] functions=@ direct=@ indirect=@ with-indirect=@]
  =/  c  (count-2 nomm.en)
  :^    +(functions)
      (add direct direct.c)
    (add indirect indirect.c)
  ?:(=(0 indirect.c) with-indirect +(with-indirect))
::
=|  =long-ska
=.  long-ska
  ~>  %bout.[0 leaf+"boot poke"]
  +:(ska-poke [&+~ hoot-fol] long-ska)
=/  boot  (metrics long-ska)
=/  subject  ..ride:hoot
=/  formula=^
  =>  subject
  ;;  ^
  !=
  (ride %noun '42')
::
=^  res  long-ska
  ~>  %bout.[0 leaf+"ride poke"]
  (ska-poke [&+subject formula] long-ska)
=/  ride  (metrics long-ska)
:-  %noun
:~  boot+boot
    ride+ride
    ride-only+[(sub functions.ride functions.boot) (sub indirect.ride indirect.boot) (sub with-indirect.ride with-indirect.boot)]
==
