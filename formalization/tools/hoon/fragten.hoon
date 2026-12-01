=/  lib  .
::  a %10 holding a %6 in either part (C15: +into in the new relation):
::  [10 [a v] q] at the axes 1, 2, 3, 6 (an axis the edited noun may lack),
::  the new part and the edited noun from pools with a %6 (a %6 itself, under
::  a %4, in a cons, with a crash branch, a %10 again, an [8 b c]);
::  each at the top, in a cons (head and tail), as a %6 test (twice), as a %6
::  branch, under %4, %3, %5 (both sides), as the p and the q of a %7, as the
::  b of an [8 b c], and as either part of another %10
=/  t0  [5 [0 2] [0 3]]
=/  vs=(list *)
  :~  [0 1]
      [6 t0 [0 2] [0 3]]
      [4 [6 [3 [0 1]] [1 1] [0 3]]]
      [[6 [3 [0 1]] [0 1] [1 5]] [0 1]]
      [0 0]
      [10 [2 [6 [3 [0 1]] [1 0] [0 2]]] [0 1]]
  ==
=/  qs=(list *)
  :~  [0 1]
      [6 [3 [0 1]] [0 1] [[1 1] [1 2]]]
      [[0 1] [6 [3 [0 1]] [0 1] [0 3]]]
      [6 [3 [0 1]] [0 1] [0 0]]
      [10 [3 [1 4]] [6 [3 [0 1]] [[0 1] [0 1]] [0 1]]]
      [8 [0 1] [6 [3 [0 2]] [0 2] [0 3]]]
  ==
=/  axes=(list *)  ~[1 2 3 6]
=/  base=(list *)
  %-  zing
  %+  turn  axes
  |=  a=*
  ^-  (list *)
  %-  zing
  %+  turn  vs
  |=  v=*
  ^-  (list *)
  (turn qs |=(q=* `*`[10 [a v] q]))
=/  fols=(list *)
  %-  zing
  %+  turn  base
  |=  f=*
  ^-  (list *)
  :~  f
      [f [0 1]]
      [[0 1] f]
      [6 [3 f] [1 42] f]
      [6 f [1 1] [1 2]]
      [6 [3 [0 1]] f [0 0]]
      [4 f]
      [3 f]
      [5 f [0 1]]
      [5 [0 1] f]
      [7 f [0 2]]
      [7 [[0 1] [0 1]] f]
      [8 f [0 2]]
      [10 [2 f] [[0 1] [0 1]]]
      [10 [3 [0 1]] f]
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
