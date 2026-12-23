::  Track RN1 run 41 (the seventh Hoon round of 2026-12-23: on the cold path of a deferred %mean +soft-emit hands
::  +soft-cons the callee's sock with axis 2 known as the arm's formula): the hand programs of track FIN (run
::  eighteen, fin/r18/hd/repro.hoon, drvH16.hoon, drvH7.hoon, drvH14.hoon) as cases of the dump of sccreal.py --hint,
::  each poked on its three subjects [K F 1 T] (T = [5 9], 7, [6 9]) as known socks, in FIN's order, in one threaded
::  state.  The formula is [2 [0 3] 11 [%slog 1 0 %bar] 0 2]: K on [F 1 T].  repro: the bake of F's bell does not
::  know axis 2 and K's need has nothing there (the witness: the cold block of K began with [%imm 0 r]).  h16: K
::  without the second site of F (the bell knows axis 2).  h7, h14: the request is lifted to K's entry (no cold path
::  in K).  The loop is the loop of tools/hoon/epbck.hoon.
=/  g=*  [6 [0 6] [0 7] 2 [[0 2] [1 0] 0 7] 0 2]
=/  h=*  [7 [2 [0 1] 1 0 1] 0 6]
=/  f=*  [7 [11 [%slog 1 0 %foo] 0 1] 7 [2 [0 1] 1 0 1] 11 [%mean [1 h] 0 3] 1 99]
=/  k=*  [8 [2 [[1 g] [1 1] 0 7] 1 g] 11 [%mean [0 6] 0 2] 6 [0 14] [2 [[0 15] 1 3 4] 0 6] 0 0]
=/  k16=*  [8 [2 [[1 g] [1 1] 0 7] 1 g] 11 [%mean [0 6] 0 2] 6 [0 14] [1 0] 0 0]
=/  f7=*  [7 [11 [%slog 1 0 %foo] 0 1] 7 [2 [0 1] 1 0 1] 0 6]
=/  k7=*  [11 [%mean [0 2] 0 7] 6 [0 6] [2 [[0 7] 0 7] 0 2] 0 0]
=/  big=*  =/  n=@  60  |-  ^-  *  ?:  =(0 n)  [0 2]  [[0 2] $(n (dec n))]
=/  g14=*  [7 [2 [0 1] 1 0 1] 8 big 0 7]
=/  k14=*  [8 [2 [[1 0] 0 7] 1 g14] 11 [%mean [0 6] 0 2] 6 [0 14] [2 [[0 15] 1 3 4] 0 6] 0 0]
=/  fn=*  [2 [0 3] 11 [%slog 1 0 %bar] 0 2]
=/  three  |=([kk=* ff=*] `(list *)`~[[kk ff 1 [5 9]] [kk ff 1 7] [kk ff 1 [6 9]]])
=/  progs=(list [nam=@tas fol=* subs=(list *)])
  :~  [%repro fn (three k f)]
      [%h16 fn (three k16 f)]
      [%h7 fn (three k7 f7)]
      [%h14 fn (three k14 f)]
  ==
=/  cases=(list [nam=@tas sok=sock fol=*])
  %-  zing
  %+  turn  progs
  |=  [nam=@tas fol=* subs=(list *)]
  =/  i=@  0
  |-  ^-  (list [nam=@tas sok=sock fol=*])
  ?~  subs  ~
  :-  [(cat 3 nam (add '0' i)) &+i.subs fol]
  $(subs t.subs, i +(i))
|-  ^-  @
?~  cases
  ~&  ^-  *
      :-  %code
      %+  turn  ~(tap by code.long-ska.state)
      |=([k=bell v=code-entry] [k nomm.v pure.v])
  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [sok.i.cases ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
~&  ^-  *
    :-  %oe
    %+  turn  ~(tap by nary.cache.state)
    |=([k=bell s=straight] [(mug k) need.s (~(get by sure.cache.state) k)])
$(cases t.cases)
