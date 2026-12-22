::  Track RN1 run 39 (the Hoon round of 2026-12-22, +looks: every fold over a look set takes the axes from the largest
::  down): the programs of track FIN (run thirteen, fin/r13/hoon/mkdrv.py) as cases of the dump of sccreal.py --hint.
::  n3m: three edits at 17, 2, 6 of a noun passed to a callee that is not inlined, in a loop (the witness: a look under
::  a look at a soft entry); n3k the same without the loop; n2k two nested edits; r3m, r3k the other nesting; c3m, c3k
::  no nesting.  Each on three known subjects (a, b, c) and an unknown one (u).  Written by mklooksck.py.
=/  progs=(list [nam=@tas fol=*])
  :~
      :-  %n3m
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +17.s  w3
          =.  +2.s  [[[w4 w4] w4] w4]
          =.  +6.s  [w5 w5]
          =/  r  (foo s o)
          ?:  =(3 c)  r
          [r $(c +(c))]
          --
      (bar x x x x x x x +(t) x)
      :-  %n3k
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +17.s  w3
          =.  +2.s  [[[w4 w4] w4] w4]
          =.  +6.s  [w5 w5]
          (foo s o)
          --
      (bar x x x x x x x +(t) x)
      :-  %n2k
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +17.s  w3
          =.  +2.s  [[[w4 w4] w4] w4]
          (foo s o)
          --
      (bar x x x x x x x +(t) x)
      :-  %r3m
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +2.s  [[[w4 w4] w4] w4]
          =.  +17.s  w3
          =.  +6.s  [w5 w5]
          =/  r  (foo s o)
          ?:  =(3 c)  r
          [r $(c +(c))]
          --
      (bar x x x x x x x +(t) x)
      :-  %r3k
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +2.s  [[[w4 w4] w4] w4]
          =.  +17.s  w3
          =.  +6.s  [w5 w5]
          (foo s o)
          --
      (bar x x x x x x x +(t) x)
      :-  %c3m
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +17.s  w3
          =.  +9.s  w4
          =.  +6.s  [w5 w5]
          =/  r  (foo s o)
          ?:  =(3 c)  r
          [r $(c +(c))]
          --
      (bar x x x x x x x +(t) x)
      :-  %c3k
      =>  ^-([t=@ u=*] [0 0])
      !=
      =>  [x=?:(=(+(t) 1) u 0) t=t]
      =>  |%
        ++  id  |=  a=*  a
        ++  foo
          |=  [s=[[[[* *] *] *] [* *] *] o=*]
          ^-  *
          ?:  =(0 +7.s)
            [(id -.o) [-.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o -.o]]
          [+.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o +.o]
        ++  bar
          |=  [w1=* w2=* w3=* w4=* w5=* w6=* w7=* c=* o=*]
          ^-  *
          =/  s=[[[[* *] *] *] [* *] *]
            ?:  =(0 c)
              [[[[w1 w2] w3] w4] [w5 w6] -.w1]
            [[[[w1 w2] w3] w4] [w5 w6] -.w1]
          =.  +17.s  w3
          =.  +9.s  w4
          =.  +6.s  [w5 w5]
          (foo s o)
          --
      (bar x x x x x x x +(t) x)
  ==
=/  socks=(list [tag=@tas sok=sock])
  :~
      [%a &+[0 [[1 2] 3]]]
      [%b &+[1 [[1 2] 3]]]
      [%c &+[0 7]]
      [%u [| ~]]
  ==
=/  cases=(list [nam=@tas sok=sock fol=*])
  %-  zing
  %+  turn  progs
  |=  [nam=@tas fol=*]
  %+  turn  socks
  |=  [tag=@tas sok=sock]
  [(cat 3 nam tag) sok fol]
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
