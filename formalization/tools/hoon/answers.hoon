::  answers.hoon (track T, 2026-12-01): do the compiles RETURN?
::  The two "it answers" leaves of full17 (lemmas/Glue/Answers17.lean):
::  (root) after +ska-poke the %full poke's +compiled-mono of the root
::  returns (HaltLeaves16.root with CompLeaves16.answers at the root), and
::  (answers) %dire returns at every key of code, mono and n-ary.
::  Per case [sub fol], from the fresh state: [%full sub fol], then
::  [%dire b &] and [%dire b |] at every key b of code.  Nothing is under
::  +mule (its +mink would run the compiler interpreted): a crash ends the
::  run (exit 1) and the last line printed names the case, [%c n] the %full
::  poke, [%d n i m] the %dire of the i-th key with mono m.  `from` and
::  `skip` restart after a crash; `deep` adds the two-level formulas;
::  `keep` is the number of %full pokes in a row on one state before the
::  %dire pokes and the return to the fresh state (1: every case alone);
::  `wipe` empties nary, mono, inl and sure of the cache before each %dire
::  (as %fast does when call.cole changes), so that every %dire compiles:
::  without it the n-ary form of a key that %full compiled is a cache hit;
::  `ring` starts from the state after %fast registers the core `cor` (/mm,
::  the core of ringcall.hoon: its arms get rings at the first %full) and
::  takes `cor` as the subject and calls of its arms as the leaves.
::  Formulas: `us` (contexts) applied to `ls` (leaves), and with `deep` the
::  contexts `vs` around those.  The leaves and contexts aim at the crash
::  sites of +run: an axis into a known atom, a constant where an atom or a
::  loobean is needed, %10 at axis 0, a cons whose parts are unused, a %6
::  whose branches differ in shape, calls (direct, indirect, memo-keyed, of
::  a loop, of a gate), hints (static, dynamic, %memo, %mean, %spot, %bout,
::  %fast with a bad clue), %12.
::
=/  from=@ud  0
=/  skip=(list @ud)  ~
=/  deep=?  |
=/  keep=@ud  1
=/  wipe=?  |
=/  ring=?  |
=/  ma=*  [6 [3 [0 3]] [9 5 [10 [3 [0 7]] [0 1]]] [1 0]]
=/  mb=*  [6 [3 [0 3]] [9 4 [10 [3 [0 7]] [0 1]]] [1 1]]
=/  cor=*  [[ma mb] [1 2 3 4 5 6 0]]
=/  dec=*
  [8 [1 0] [8 [1 [6 [5 [4 [0 6]] [0 7]] [0 6] [9 2 [10 [6 [4 [0 6]]] [0 1]]]]] [9 2 [0 1]]]]
=/  gat=*  [8 [1 [[4 [0 6]] 0 0]] [9 2 [10 [6 [0 3]] [0 2]]]]
=/  unk=*  [4 [0 1]]
=/  ls=(list *)
  ?:  ring
    :~  [9 4 [0 1]]
        [9 5 [0 1]]
        [[9 4 [0 1]] [9 5 [0 1]]]
        [9 4 [10 [3 unk] [0 1]]]
        [9 4 [10 [6 unk] [0 1]]]
    ==
  :~  [0 1]
      [0 2]
      [0 3]
      [0 6]
      [0 0]
      [1 0]
      [1 1]
      [1 5]
      [1 [2 3]]
      unk
      [3 [0 1]]
      [3 unk]
      [5 [0 2] [0 3]]
      [5 unk [1 0]]
      [[0 1] [0 1]]
      [unk [1 7]]
      [[0 3] [0 2]]
      [10 [2 [1 5]] [0 1]]
      [10 [0 [0 1]] [0 1]]
      [10 [1 unk] [0 1]]
      [11 %foo [0 1]]
      [11 [%bout [1 0]] unk]
      [11 [%memo [1 0]] unk]
      [11 [%memo [0 1]] unk]
      [11 [%mean [1 %x]] unk]
      [11 [%spot [1 0]] unk]
      [11 [%fast [1 0]] [0 1]]
      [12 [1 0] [0 1]]
      [2 [0 1] [1 unk]]
      [2 [0 1] [0 2]]
      [2 [0 1] [[1 0] unk]]
      [2 [0 1] unk]
      [6 [3 unk] [0 1] [[0 1] [0 1]]]
      [6 [3 unk] [1 0] unk]
      [6 [1 0] [0 1] [0 0]]
      [6 [1 2] [0 1] [0 1]]
      [6 unk [0 1] [0 1]]
      [7 [[0 1] unk] [0 3]]
      [8 unk [[0 2] [0 3]]]
      dec
      gat
  ==
=/  us=(list $-(* *))
  :~  |=(x=* x)
      |=(x=* [4 x])
      |=(x=* [3 x])
      |=(x=* [x [0 1]])
      |=(x=* [[0 1] x])
      |=(x=* [x x])
      |=(x=* [5 x [1 0]])
      |=(x=* [5 x x])
      |=(x=* [6 [3 x] [1 0] [1 1]])
      |=(x=* [6 x [1 0] [1 1]])
      |=(x=* [6 [3 unk] x [1 0]])
      |=(x=* [6 [3 unk] x x])
      |=(x=* [6 [3 unk] x [0 0]])
      |=(x=* [6 [5 x [1 0]] x [[0 1] x]])
      |=(x=* [7 x [0 1]])
      |=(x=* [7 x [0 2]])
      |=(x=* [7 x [0 3]])
      |=(x=* [7 x unk])
      |=(x=* [7 x [1 0]])
      |=(x=* [7 [0 1] x])
      |=(x=* [7 [[0 1] unk] x])
      |=(x=* [8 x [0 2]])
      |=(x=* [8 x [0 3]])
      |=(x=* [8 x [[0 2] [0 3]]])
      |=(x=* [8 x [4 [0 2]]])
      |=(x=* [10 [1 x] [0 1]])
      |=(x=* [10 [2 x] [[0 1] [0 1]]])
      |=(x=* [10 [3 [0 1]] x])
      |=(x=* [10 [0 x] [0 1]])
      |=(x=* [2 [0 1] [1 x]])
      |=(x=* [2 x [1 [0 1]]])
      |=(x=* [2 x [1 unk]])
      |=(x=* [2 [[0 1] x] [1 [4 [0 3]]]])
      |=(x=* [2 [[0 1] x] [1 [[0 2] [0 3]]]])
      |=(x=* [2 [0 1] x])
      |=(x=* [11 %foo x])
      |=(x=* [11 [%bout [1 0]] x])
      |=(x=* [11 [%bout x] [0 1]])
      |=(x=* [11 [%memo [1 0]] x])
      |=(x=* [11 [%memo [1 [5 6]]] x])
      |=(x=* [11 [%mean x] [0 1]])
      |=(x=* [11 [%mean [1 0]] x])
      |=(x=* [11 [%mean [1 x]] unk])
      |=(x=* [11 [%spot [1 0]] x])
      |=(x=* [12 [1 0] x])
      |=(x=* [12 x [0 1]])
  ==
=/  vs=(list $-(* *))
  :~  |=(x=* [4 x])
      |=(x=* [[0 1] x])
      |=(x=* [6 [3 unk] x [1 0]])
      |=(x=* [6 [3 x] [0 1] x])
      |=(x=* [7 x [0 3]])
      |=(x=* [8 x [[0 2] [0 3]]])
      |=(x=* [2 [[0 1] x] [1 [[0 2] [0 3]]]])
      |=(x=* [11 [%memo [1 0]] x])
      |=(x=* [11 [%mean [1 0]] x])
      |=(x=* [11 [%bout [1 0]] x])
  ==
=/  one=(list *)
  %-  zing
  %+  turn  ls
  |=  l=*
  (turn us |=(u=$-(* *) (u l)))
=/  fols=(list *)
  ?.  deep  one
  %-  zing
  %+  turn  one
  |=  f=*
  (turn vs |=(v=$-(* *) (v f)))
=/  subs=(list *)  ?:(ring ~[cor] ~[0 [1 2] [[1 2] 3 4]])
=/  cases=(list [sub=* fol=*])
  %-  zing
  %+  turn  fols
  |=  f=*
  (turn subs |=(s=* [s f]))
~&  [%cases (lent cases)]
=?  ..poke  ring  +:(poke [%fast | ~[[/mm [& cor]]]])
=/  start  ..poke
=/  n=@ud  0
=/  dires=@ud  0
|-  ^-  @
?~  cases  ~&([%done %cases n %dires dires] 0)
?:  |((lth n from) ?=(^ (find ~[n] skip)))
  $(cases t.cases, n +(n))
~&  [%c n]
=?  ..poke  =(0 (mod n keep))  start
=^  p  ..poke  (poke [%full sub.i.cases fol.i.cases])
?.  =(0 (mod +(n) keep))  $(cases t.cases, n +(n))
=/  keys=(list bell)  ~(tap in ~(key by code.long-ska.state))
=/  i=@ud  0
=^  k=@ud  ..poke
  |-  ^-  [@ud _..poke]
  ?~  keys  [i ..poke]
  ~&  [%d n i &]
  =?  nary.cache.state  wipe  ~
  =?  mono.cache.state  wipe  ~
  =?  inl.cache.state  wipe  ~
  =?  sure.cache.state  wipe  ~
  =^  q  ..poke  (poke [%dire i.keys &])
  ~&  [%d n i |]
  =?  nary.cache.state  wipe  ~
  =?  mono.cache.state  wipe  ~
  =?  inl.cache.state  wipe  ~
  =?  sure.cache.state  wipe  ~
  =^  r  ..poke  (poke [%dire i.keys |])
  $(keys t.keys, i +(i))
$(cases t.cases, n +(n), dires (add dires (mul 2 k)))
