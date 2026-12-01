=/  lib  .
::  phase F, the pass-through case (track C18): a part with fresh lazy
::  blocks whose sure need is a register of its own goal (the head [0 1] of
::  a cons whose tail holds the %6, a [7 [0 1] _] around it), under a first
::  part that makes an atom or a cell.  The fill that the first part puts
::  into the lazy blocks reads that register (fragfdump.py: 940 such reads)
=/  q0=*  [6 [3 [0 1]] [0 2] [4 [0 1]]]
=/  q1=*  [6 [3 [0 1]] [6 [5 [0 2] [0 3]] [0 2] [1 1]] [0 1]]
=/  ps=(list *)
  :~  [4 [0 2]]
      [4 [0 1]]
      [3 [0 1]]
      [5 [0 2] [0 3]]
      [7 [4 [0 2]] [3 [0 1]]]
      [[0 1] [4 [0 3]]]
      [6 [5 [0 2] [0 3]] [0 2] [0 3]]
      [0 1]
  ==
=/  xs=(list *)
  :~  [[0 1] q0]
      [q0 [0 1]]
      [7 [0 1] [[0 1] q0]]
      [[0 1] [7 [0 1] q1]]
      [[0 1] [[0 1] q0]]
  ==
=/  zs=(list *)
  :~  [4 [0 2]]
      [[0 3] [0 2]]
      [5 [0 2] [0 3]]
      [3 [0 3]]
      [4 [0 6]]
      [6 [3 [0 2]] [0 3] [4 [0 2]]]
  ==
=/  fols=(list *)
  %-  zing
  %+  turn  ps
  |=  p=*
  ^-  (list *)
  %-  zing
  %+  turn  xs
  |=  x=*
  ^-  (list *)
  %-  zing
  %+  turn  zs
  |=  z=*
  ^-  (list *)
  :~  [7 p [7 x z]]
      [[7 p [7 x z]] [0 1]]
      [6 [3 [7 p [7 x z]]] [1 42] [0 1]]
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
