=/  lib  .
::  every hint-free, call-free shape that was outside Frag0 before C13:
::  (b) a [7 p q] whose p holds %3 %4 %5 %6 %10, (f) a %6 under a %next goal
::  with entries (p of a %7 whose q holds a %6), (a) %10, (e) [0 0]
=/  t0  [5 [0 2] [0 3]]
=/  ps=(list *)
  :~  [4 [0 2]]
      [3 [0 1]]
      [5 [0 2] [0 3]]
      [6 t0 [0 2] [0 3]]
      [6 [3 [0 1]] [0 1] [[0 1] [0 1]]]
      [[6 t0 [0 1] [1 1]] [4 [0 3]]]
      [[3 [0 2]] [5 [0 1] [0 1]]]
      [10 [2 [0 3]] [0 1]]
      [10 [3 [6 t0 [1 0] [0 0]]] [0 1]]
      [10 [1 [1 7]] [[0 1] [0 1]]]
      [0 0]
      [[0 1] [0 0]]
      [7 [6 t0 [0 1] [[0 3] [0 2]]] [[0 3] [0 2]]]
      [0 1]
  ==
=/  qs=(list *)
  :~  [0 1]
      [0 2]
      [4 [0 1]]
      [3 [0 1]]
      [5 [0 2] [0 3]]
      [[0 3] [0 2]]
      [6 [3 [0 1]] [0 2] [4 [0 1]]]
      [6 [3 [0 1]] [6 [5 [0 2] [0 3]] [0 2] [1 1]] [0 0]]
      [6 [3 [0 2]] [[0 3] [0 2]] [0 3]]
      [10 [2 [1 5]] [0 1]]
      [10 [6 [0 3]] [0 1]]
      [[6 [3 [0 1]] [0 2] [1 1]] [6 [3 [0 1]] [0 3] [1 2]]]
      [0 0]
  ==
=/  sevens=(list *)
  %-  zing
  %+  turn  ps
  |=  p=*
  (turn qs |=(q=* [7 p q]))
=/  fols=(list *)
  %-  zing
  %+  turn  sevens
  |=  f=*
  :~  f
      [f [0 1]]
      [6 [3 f] [1 42] f]
      [6 [3 [0 1]] f [0 0]]
  ==
=/  subs=(list *)  ~[[1 1] [1 2] 5 [0 1] [[0 1] 2] [[1 2] 3 4]]
=/  cases=(list [sub=* fol=*])
  %-  zing
  %+  turn  fols
  |=  f=*
  (turn subs |=(s=* [s f]))
=/  bad=@ud  0
=/  n=@ud  0
|-  ^-  @
?~  cases  ~&([%done %cases n %bad bad] bad)
=/  a=toon  (mook (mink [sub fol]:i.cases ~))
=^  ton=tone  ..^poke  (eval-top [sub fol]:i.cases ~)
=^  b=toon  ..^poke  (eval-mook ton)
~?  !=(a b)  [%differ sub=sub.i.cases fol=fol.i.cases mock=a ska=b]
$(cases t.cases, n +(n), bad ?:(=(a b) bad +(bad)))
