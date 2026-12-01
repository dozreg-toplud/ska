=/  lib  .
=/  t0  [5 [0 2] [0 3]]
=/  tc
  |=  n=@
  ^-  *
  ?:  =(0 n)  t0
  [6 $(n (dec n)) [1 0] [1 1]]
=/  tm
  |=  n=@
  ^-  *
  ?:  =(0 n)  t0
  ?:  =(0 (mod n 2))  [6 $(n (dec n)) [1 0] [1 1]]
  [6 t0 $(n (dec n)) [1 1]]
::  a %6 whose test is a %4, %3, %5 (around %6s), a %6 or %7 of them, a cons
=/  tests=(list [@tas *])
  :~  [%four [4 [6 t0 [0 2] [0 3]]]]
      [%four0 [4 [0 2]]]
      [%four300 [4 (tc 300)]]
      [%three [3 [6 t0 [0 1] [0 2]]]]
      [%three300 [3 (tm 300)]]
      [%five [5 [6 t0 [0 2] [1 1]] [0 3]]]
      [%five300 [5 (tc 300) (tm 299)]]
      [%sixu [6 [3 [0 1]] [4 [0 2]] [5 [0 3] [6 t0 [1 1] [1 0]]]]]
      [%sevenu [7 [[0 3] [0 2]] [4 [6 [5 [0 2] [0 3]] [0 2] [0 3]]]]]
      [%fourfour [4 [4 [0 2]]]]
      [%cons [[0 2] [6 t0 [1 0] [1 1]]]]
      [%consc [[0 2] [0 3]]]
  ==
=/  fols=(list [@tas *])
  %-  zing
  %+  turn  tests
  |=  [n=@tas c=*]
  :~  [n [6 c [1 42] [1 43]]]
      [n [[6 c [1 42] [1 43]] [0 1]]]
      [n [7 [[6 c [1 42] [1 43]] [0 1]] [6 [6 c [1 0] [1 1]] [0 2] [0 3]]]]
  ==
=/  subs=(list *)  ~[[1 1] [1 2] 5 [0 1] [0 0] 0]
=/  cases=(list [nam=@tas sub=* fol=*])
  %-  zing
  %+  turn  fols
  |=  [n=@tas f=*]
  (turn subs |=(s=* [n s f]))
=/  bad=@ud  0
|-  ^-  @
?~  cases  ~&([%done %bad bad] bad)
=/  a=toon  (mook (mink [sub fol]:i.cases ~))
=^  ton=tone  ..^poke  (eval-top [sub fol]:i.cases ~)
=^  b=toon  ..^poke  (eval-mook ton)
~&  ?:  =(a b)  [nam.i.cases %same ?:(?=(%2 -.a) [%2 (lent p.a)] ?:(?=(%0 -.a) ?@(p.a a %0) a))]
    [nam.i.cases %differ mock=a ska=b]
$(cases t.cases, bad ?:(=(a b) bad +(bad)))
