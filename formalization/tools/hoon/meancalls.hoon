::  meancalls.hoon (track G5, 2026-12-01): the leaf `MeanCalls` of
::  lemmas/Glue/Instance17.lean (`FinTabOK.means`).  Is the trap bell of
::  every [%mean p b q body k] nomm of a code entry among calls.long-ska of
::  that entry?  (+fol-loop analyses the trap as a direct call with
::  `defer &`, lines 2714 to 2724; the hinted +compile-unary reads the purity
::  of the trap, +mean-konst; the model's environment `envD` answers only at
::  the bells the key reaches through `calls`.)
::  After 52 %full pokes with %mean hints (constant traps, traps that read
::  the payload, traps that call a loop; at the root, inside a called arm
::  and inside a loop, where the subject is not known), for every entry of
::  code.long-ska: its trap bells [bell constant?], and how many are in
::  the entry's calls.  Result: %missing 0.
=/  lp  |=(n=@ [6 [5 [0 3] [1 n]] [1 n] [9 2 [10 [3 [4 0 3]] [0 1]]]])
=/  cl  |=(n=@ [7 [[1 (lp n)] [0 1]] [9 2 [0 1]]])
=/  cn  |=(n=@ [7 [[1 (cl n)] [0 1]] [9 2 [0 1]]])
=/  r=*  [6 [3 [0 3]] [9 2 [10 [3 [0 7]] [0 1]]] [0 3]]
=/  mn  |=([t=* b=*] `*`[11 [%mean t] b])
=/  lpm  |=([n=@ t=*] `*`[6 [5 [0 3] [1 n]] [1 n] (mn t [9 2 [10 [3 [4 0 3]] [0 1]]])])
=/  ts=(list *)
  :~  [[1 [1 %leaf 120]] [0 1]]
      [[1 [0 3]] [0 1]]
      [[1 [4 [1 41]]] [0 1]]
      [[1 [11 [%slog [1 0 %foo]] [1 7]]] [0 1]]
      [[1 [0 6]] [[1 5] [0 1]]]
      [[1 [6 [3 [0 3]] [1 1] [1 2]]] [0 1]]
      [[1 [8 [1 r] [9 2 [0 1]]]] [0 1]]
      [[1 [7 [0 3] (cl 31)]] [0 1]]
  ==
=/  ls=(list *)
  :~  [[1 [1 %leaf 120]] [0 1]]
      [[1 [0 7]] [0 1]]
      [[1 [4 [0 7]]] [0 1]]
      [[1 [6 [5 [0 7] [1 9]] [1 1] [1 2]]] [0 1]]
  ==
=/  cmds=(list *)
  %-  zing
  :~  (turn ts |=(t=* `*`[%full 5 (mn t [4 [0 1]])]))
      (turn ts |=(t=* `*`[%full 5 (mn t (cl 32))]))
      (turn ts |=(t=* `*`[%full 5 (mn t (cn 33))]))
      (turn ts |=(t=* `*`[%full 5 [7 [[1 (mn t [4 [0 3]])] [0 1]] [9 2 [0 1]]]]))
      (turn ts |=(t=* `*`[%full 5 [4 (mn t (mn [[1 [1 %leaf 121]] [0 1]] [0 1]))]]))
      (turn ls |=(t=* `*`[%full 5 [7 [[1 (lpm 9 t)] [0 1]] [9 2 [0 1]]]]))
      (turn ls |=(t=* `*`[%full 5 [11 %bout [7 [[1 (lpm 11 t)] [0 1]] [9 2 [0 1]]]]]))
      (turn ls |=(t=* `*`[%full 6 [7 [[1 (lpm 12 t)] [0 1]] [9 2 [0 1]]]]))
  ==
=/  mbells
  |=  n=*
  ^-  (list [* ?])
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   (weld $(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
    %11  ?@  +<.n  $(n +>-.n)
         (weld $(n +<+.n) $(n +>-.n))
    %12  (weld $(n +<.n) $(n +>.n))
    %mean  =/  r  (weld $(n +<.n) $(n +>+<.n))
           [[+>-.n ?=(^ +>+>+.n)] r]
  ==
=|  np=@ud
|-
?^  cmds
  =^  p  ..poke  (poke i.cmds)
  $(cmds t.cmds, np +(np))
=/  ents=(list [b=bell e=code-entry])  ~(tap by code.long-ska.state)
=/  nk=@ud  (lent ents)
=|  [ne=@ud nt=@ud nc=@ud nin=@ud ncin=@ud]
|-
?~  ents
  ~&  [%total %pokes np %keys nk %entries-with-mean ne %traps nt %constant nc %in-calls nin %constant-in-calls ncin %missing (sub nt nin)]
  0
=/  mb=(list [* ?])  (mbells `*`nomm.e.i.ents)
?~  mb  $(ents t.ents)
=/  cs=(list *)
  (turn ~(tap in (~(gut by calls.long-ska.state) b.i.ents ~)) |=(k=bell `*`k))
=/  hits=(list [* ?])  (skim `(list [* ?])`mb |=([m=* c=?] (lien cs |=(j=* =(j m)))))
=/  nm=@ud  (lent `(list [* ?])`mb)
~?  !=((lent hits) nm)  [%missing fol.b.i.ents %traps nm %in-calls (lent hits)]
%=  $
  ents  t.ents
  ne    +(ne)
  nt    (add nt nm)
  nc    (add nc (lent (skim `(list [* ?])`mb |=([m=* c=?] c))))
  nin   (add nin (lent hits))
  ncin  (add ncin (lent (skim hits |=([m=* c=?] c))))
==
