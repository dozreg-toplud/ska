::  Track I5 (LEDGER 10 `scc`, lemmas/Glue/SccLeaf.lean, 2026-12-01): what
::  +compile-scc writes, and whether it depends on the cache it starts from
::  (the leaves SccFinal.mono / ret / nary and DFix).
::  Per case: the poke and +compiled-mono of the gate call (as softopt.hoon),
::  which leaves the cache c0 (mono, nary, sure, inl not empty).  Then for
::  every SCC S of a bell of nary.c0, +compile-scc on S from three caches:
::    cb: c0 without the members of S in nary, sure, inl (the callees cached);
::    cs: c0 without the members of S in nary only (their sure entries stale);
::    ca: c0 with nary, sure, inl empty (the callees compiled by the runs).
::  %sw and %sx lines: the case, |S|, and
::    %same   the map from cb is c0's entries of S (the first compile made
::            them inside other runs, this one alone: one straight per bell);
::    %mono   mono.cache is kept;         %ret  the map is inside the new nary;
::    %old    every entry of nary.cb is kept;
::    %new    nary has |S| more keys (with %old and %ret: the members of S);
::    %sure   sure.cache after is sure.c0;
::    %stale  the map from cs is the same;
::    %fresh  the map from ca is the same, and every entry of the nary it
::            leaves is c0's (each nested compile writes the same straight).
::  Result (sccwrites.txt, 2026-12-01, 35 s): 7 SCCs, every check %.y, r4-9
::  included.
::  Cases: q5 (softopt.hoon: two members, a soft call), oc (a member calling a
::  loop outside its SCC), r4-9 (pessfinal.py: the final pass pessimizes).
::
=/  cases=(list [nam=@tas gat=*])
  :~  :-  %q5  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %oc  =>  ~  =<  p
        |%  ++  h  |=([n=@ x=*] ?:(.=(n 9) x (h .+(n) [x x])))
            ++  p  |=([m=@ y=*] ?:(.=(m 9) (h 0 y) (p .+(m) [y m])))
        --
      :-  %r4-9  =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] [[?:(.=(-.s +.s) (p [[c.s a.s] [b.s c.s]]) (p [[c.s a.s] +.s])) ?:(.=(0 (p [[c.s a.s] [b.s c.s]])) ?:(.=(a.s 0) +.s -.a.s) (p [+.s [a.s b.s]]))] (p [[a.s c.s] [a.s c.s]])])
        --
  ==
=/  sub
  |=  [a=(map bell straight) b=(map bell straight)]
  ^-  ?
  (levy ~(tap by a) |=([k=bell v=straight] =((~(get by b) k) `v)))
|-  ^-  @
?~  cases  0
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  [8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
=/  c0=comp-cache  cache.state
=/  keys=(list bell)  ~(tap in ~(key by nary.c0))
=/  dd=@
  |-  ^-  @
  ?~  keys  0
  =/  s=(set bell)  (~(gut by sccs.c0) i.keys ~)
  =/  tp=(list bell)  ~(tap in s)
  ::  each SCC once, at its first member
  ::
  ?:  |(=(0 (lent tp)) !=(i.keys (snag 0 tp)))  $(keys t.keys)
  =/  cs=comp-cache  c0(nary (~(rep in s) |=([b=bell m=_nary.c0] (~(del by m) b))))
  =/  cb=comp-cache
    %=  cs
      sure  (~(rep in s) |=([b=bell m=_sure.c0] (~(del by m) b)))
      inl   (~(rep in s) |=([b=bell m=_inl.c0] (~(del by m) b)))
    ==
  =/  ca=comp-cache  c0(nary ~, sure ~, inl ~)
  =/  lon  [code jets calls]:long-ska.state
  =/  rb  (compile-scc s lon jets-hot.state cb)
  =/  rs  (compile-scc s lon jets-hot.state cs)
  =/  ra  (compile-scc s lon jets-hot.state ca)
  =/  mine=(map bell straight)
    (~(gas by *(map bell straight)) (turn ~(tap in s) |=(b=bell [b (~(got by nary.c0) b)])))
  ~&  :*  %sw  nam.i.cases  ~(wyt in s)
          %same  =(-.rb mine)
          %mono  =(mono.cache.rb mono.cb)
          %ret  (sub -.rb nary.cache.rb)
          %old  (sub nary.cb nary.cache.rb)
      ==
  ~&  :*  %sx  nam.i.cases  ~(wyt in s)
          %new  =(~(wyt by nary.cache.rb) (add ~(wyt by nary.cb) ~(wyt in s)))
          %sure  =(sure.cache.rb sure.c0)
          %stale  =(-.rs mine)
          %fresh  &(=(-.ra mine) (sub nary.cache.ra nary.c0))
      ==
  $(keys t.keys)
$(cases t.cases)
