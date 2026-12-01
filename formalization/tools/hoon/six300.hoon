=/  lib  .
=/  t0  [5 [0 2] [0 3]]
=/  tc
  |=  n=@
  ^-  *
  ?:  =(0 n)  t0
  [6 $(n (dec n)) [1 0] [1 1]]
=/  tb
  |=  n=@
  ^-  *
  ?:  =(0 n)  t0
  [6 t0 $(n (dec n)) [1 1]]
=/  tm
  |=  n=@
  ^-  *
  ?:  =(0 n)  t0
  ?:  =(0 (mod n 2))  [6 $(n (dec n)) [1 0] [1 1]]
  [6 t0 $(n (dec n)) [1 1]]
=/  fols=(list [@tas *])
  :~  [%c300 [6 (tc 300) [1 42] [1 43]]]
      [%b300 [6 (tb 300) [1 42] [1 43]]]
      [%m300 [6 (tm 300) [1 42] [1 43]]]
      [%c300n [[6 (tc 300) [1 42] [1 43]] [0 1]]]
      [%b300n [[6 (tb 300) [1 42] [1 43]] [0 1]]]
      [%m300n [7 [[6 (tm 300) [1 42] [1 43]] [0 1]] [6 (tb 260) [0 2] [0 3]]]]
  ==
=/  subs=(list *)  ~[[1 1] [1 2] 5]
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
