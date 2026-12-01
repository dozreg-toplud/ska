=/  lib  .
::  phase F (track C16): a [7 p q] whose q holds a %6 and whose p holds a
::  %3 %4 %5 %6 %10 (p runs under a goal with entries, the lazy blocks of
::  q's %6), in the formula forms [7 p q] and [8 b c], nested, with one and
::  several %6 in q, as a %6 test and branch, in a cons, under %4
=/  t0  [5 [0 2] [0 3]]
=/  ps=(list *)
  :~  [4 [0 2]]
      [4 [0 1]]
      [3 [0 1]]
      [3 [0 2]]
      [5 [0 2] [0 3]]
      [5 [0 1] [1 1]]
      [6 t0 [0 2] [0 3]]
      [6 [3 [0 1]] [0 1] [[0 1] [0 1]]]
      [6 [3 [0 1]] [4 [0 3]] [3 [0 1]]]
      [10 [2 [0 3]] [0 1]]
      [10 [3 [4 [0 2]]] [0 1]]
      [10 [1 [3 [0 1]]] [[0 1] [0 1]]]
      [[4 [0 2]] [3 [0 3]]]
      [[6 t0 [0 1] [1 1]] [4 [0 3]]]
      [[3 [0 2]] [5 [0 1] [0 1]]]
      [[0 1] [4 [0 3]]]
      [7 [4 [0 2]] [3 [0 1]]]
      [7 [6 t0 [0 1] [[0 3] [0 2]]] [4 [0 3]]]
  ==
::  second parts on the subject x (the product of p)
=/  qs=(list *)
  :~  [6 [3 [0 1]] [0 2] [4 [0 1]]]
      [6 [3 [0 1]] [6 [5 [0 2] [0 3]] [0 2] [1 1]] [0 1]]
      [6 [3 [0 1]] [6 [3 [0 2]] [0 4] [0 3]] [6 [5 [0 1] [1 0]] [1 7] [4 [0 1]]]]
      [6 [6 [3 [0 1]] [3 [0 2]] [1 0]] [0 6] [0 1]]
      [[6 [3 [0 1]] [0 2] [1 1]] [6 [3 [0 1]] [0 3] [4 [0 1]]]]
      [4 [6 [3 [0 1]] [0 2] [0 1]]]
      [7 [6 [3 [0 1]] [0 2] [0 1]] [6 [3 [0 1]] [0 3] [4 [0 1]]]]
      [6 [3 [0 1]] [[0 3] [0 2]] [0 0]]
      [10 [2 [6 [3 [0 1]] [0 3] [1 9]]] [6 [3 [0 1]] [0 1] [[0 1] [0 1]]]]
      [6 [5 [0 1] [1 1]] [1 3] [6 [3 [0 1]] [0 5] [0 1]]]
  ==
::  bodies of an [8 b c] on the subject [x s]: the same, x at axis 2
=/  cs=(list *)
  :~  [6 [3 [0 2]] [0 4] [4 [0 2]]]
      [6 [3 [0 2]] [0 3] [[0 2] [0 3]]]
      [6 [5 [0 2] [0 3]] [0 2] [6 [3 [0 3]] [0 6] [4 [0 2]]]]
      [[6 [3 [0 2]] [0 5] [0 3]] [6 [3 [0 3]] [0 2] [1 1]]]
  ==
=/  sevens=(list *)
  %-  zing
  %+  turn  ps
  |=  p=*
  %+  weld  `(list *)`(turn qs |=(q=* [7 p q]))
  %+  weld  `(list *)`(turn cs |=(c=* [8 p c]))
  ^-  (list *)
  :~  [7 p [7 [4 [0 1]] [6 [3 [0 1]] [0 2] [4 [0 1]]]]]
      [7 [7 [0 1] p] [6 [3 [0 1]] [0 2] [4 [0 1]]]]
      [7 [0 1] [7 p [6 [3 [0 1]] [0 2] [4 [0 1]]]]]
      [8 p [8 [4 [0 2]] [6 [3 [0 2]] [0 6] [0 3]]]]
  ==
=/  fols=(list *)
  %-  zing
  %+  turn  sevens
  |=  f=*
  :~  f
      [f [0 1]]
      [[0 1] f]
      [6 [3 f] [1 42] f]
      [6 [3 [0 1]] f [0 0]]
      [4 f]
      [7 f [6 [3 [0 1]] [0 1] [4 [0 1]]]]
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
