=/  lib  .
::  the formula forms of a hint-free, call-free nomm that hold a %6 (C14):
::  [8 b c], [9 a c], a [2 b c] with a constant formula part, a %10 with a
::  %6 in either part, an atom formula next to a %6, [7 [0 0] q];
::  each at the top, in a cons, as a %6 test, as a %6 branch, as the p and
::  as the q of a %7
=/  t0  [5 [0 2] [0 3]]
=/  bs=(list *)
  :~  [0 1]
      [4 [0 2]]
      [6 t0 [0 2] [0 3]]
      [1 7]
      5
      [[0 3] [0 2]]
  ==
=/  cs=(list *)
  :~  [0 2]
      [0 3]
      [6 [3 [0 2]] [0 6] [4 [0 2]]]
      [6 [5 [0 6] [0 7]] [0 2] [0 0]]
      [[6 [3 [0 2]] [1 1] [0 3]] [0 2]]
      [10 [2 [6 [3 [0 2]] [0 3] [1 9]]] [0 1]]
      [8 [0 2] [6 [3 [0 2]] [0 6] [0 2]]]
      [0 0]
  ==
=/  eights=(list *)
  %-  zing
  %+  turn  bs
  |=  b=*
  (turn cs |=(c=* [8 b c]))
=/  arms=(list *)
  :~  [6 [3 [0 3]] [0 6] [0 3]]
      [6 [5 [0 6] [0 7]] [1 0] [0 0]]
      [4 [6 [3 [0 3]] [1 1] [0 3]]]
      [[0 3] [6 [3 [0 3]] [0 7] [1 2]]]
  ==
=/  nines=(list *)
  %+  weld
    (turn arms |=(a=* [9 2 [[1 a] [0 1]]]))
  ^-  (list *)
  :~  [9 2 [6 [3 [0 1]] [[1 [0 3]] [0 1]] [[1 [4 [0 3]]] [0 1]]]]
      [9 2 [[1 [6 [3 [0 3]] [0 6] [0 3]]] [6 t0 [0 2] [0 3]]]]
      [9 5 [0 1]]
  ==
=/  twos=(list *)
  %-  zing
  %+  turn  `(list *)`~[[0 1] [6 t0 [0 2] [0 3]] [[0 1] [0 1]]]
  |=  b=*
  %+  turn  `(list *)`~[[0 1] [6 [3 [0 1]] [0 2] [4 [0 1]]] [6 [3 [0 2]] [0 3] [0 0]] [[6 [3 [0 1]] [1 1] [0 3]] [0 1]] [0 0]]
  |=(g=* [2 b [1 g]])
=/  tens=(list *)
  :~  [10 [2 [6 t0 [0 2] [0 3]]] [0 1]]
      [10 [3 [0 2]] [6 [3 [0 1]] [0 1] [[1 1] [1 2]]]]
      [10 [1 [6 [3 [0 1]] [0 2] [1 3]]] [6 [3 [0 1]] [0 1] [0 0]]]
      [10 [6 [6 [3 [0 3]] [1 0] [0 2]]] [[0 1] [0 1]]]
      [10 [2 [4 [0 3]]] [6 t0 [[0 1] [0 1]] [0 1]]]
  ==
=/  atoms=(list *)
  :~  [6 [3 [0 1]] 5 [0 1]]
      [6 [3 [0 1]] [0 1] 5]
      [6 5 [0 1] [0 1]]
      [[6 [3 [0 1]] [0 2] [1 1]] 7]
      [7 [0 0] [6 [3 [0 1]] [0 2] [0 1]]]
      [7 3 [6 [3 [0 1]] [0 2] [0 1]]]
      [7 [6 [3 [0 1]] [0 2] [0 1]] 3]
      [3 [6 [3 [0 1]] 5 [0 1]]]
      [5 [6 [3 [0 1]] [0 2] [0 1]] 9]
      [4 [6 [3 [0 1]] 9 [1 1]]]
      [8 [6 [3 [0 1]] 5 [0 1]] [0 2]]
  ==
=/  base=(list *)  :(weld eights nines twos tens atoms)
=/  fols=(list *)
  %-  zing
  %+  turn  base
  |=  f=*
  :~  f
      [f [0 1]]
      [6 [3 f] [1 42] f]
      [6 [3 [0 1]] f [0 0]]
      [7 f [6 [3 [0 1]] [0 2] [0 1]]]
      [7 [[0 1] [0 1]] f]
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
