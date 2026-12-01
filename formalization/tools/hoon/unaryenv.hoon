::  unaryenv.hoon (track G3, lemmas/Glue/Instance17.lean, FINDING 2): the
::  leaf `UnaryEnvIsR D hz` (lemmas/Glue/Assemble16.lean) asks the
::  whole-subject compile of a hint-free key to give the same code under
::  EVERY `need`.  Here, on the real compiler, at states reached by %full
::  pokes (jets-hot stays ~): the hint-free code entries that hold a direct
::  call with no memo key (`[%2 p q [~ b ~]]`), and for each such call the
::  need of the callee in nary.cache (what `+compile-unary` reads).  The
::  needs are not all one shape, so the environment matters at reached keys.
::
::  G4 (2026-12-01), the leaf `UnaryEnvIsR Ar D` as restated
::  (lemmas/Glue/Assemble17.lean): where the pokes run +compile-unary
::  (`UnaryRun`: a reached state after +scc-of), the environment of K's
::  record (the needs nary.cache and sure.cache hold after the run) compiles
::  the key's nomm as `D.env`, a function of the table, does.  Checked here
::  after every poke, at EVERY key of the code table (gates take the state
::  as an argument):
::    %run  the WARM run (the state's own cache) against the COLD run (the
::          empty cache, the same code, jets, calls, jets-hot): %code the
::          straights equal / different / a run crashed; %need, %sure: for
::          each direct callee with no memo key, its need in nary.cache and
::          its entry of sure.cache after the warm run against the cold
::          run's (equal / different / absent in either); %nary: every
::          nary.cache entry the cold run made against the warm cache's.
::    %doc  the statement WITHOUT `UnaryRun` (every PGood6 state) is false:
::          the callee's nary.cache entry replaced by the entry of another
::          bell whose need differs (the state stays PGood6: no clause of it
::          reads a straight of nary.cache), then +compile-unary of the
::          caller: %differs (the code is not the warm run's), %same, %crash.
=/  fc=*
  !=
  =>  ~
  =<  b
  ~%  %c  ~  ~
  |%
  ++  a  42
  ++  b  [a 3]
  --
=/  fg=*
  !=
  =>  ~
  =<  (f 3 4)
  |%
  ++  f  |=([a=@ b=@] [b a])
  --
=/  dec=*  [8 [1 0] 8 [1 6 [5 [0 30] 4 0 6] [0 6] 9 2 10 [6 4 0 6] 0 1] 9 2 0 1]
=/  even=*  [6 [5 [1 0] 0 6] [1 0] 6 [5 [1 1] 0 6] [1 1] 9 2 10 [6 8 [9 2 10 [6 0 14] 0 7] 9 2 0 1] 0 1]
=/  cmds=(list [s=* f=*])
  :~  [0 fc]
      [0 fg]
      [7 dec]
      [[even [5 0]] [9 2 0 1]]
      [0 [11 [%bout 1 0] fg]]
      [0 [11 %bout fc]]
      [9 [11 [%bout 1 0] dec]]
      [[even [7 0]] [11 [%bout 1 0] [9 2 0 1]]]
      [[even [5 0]] [7 [0 1] [9 2 0 1]]]
  ==
=/  noh
  |=  n=*
  ^-  ?
  ?@  n  &
  ?^  -.n  &($(n -.n) $(n +.n))
  ?+  -.n  &
    %2   &($(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   &($(n +<.n) $(n +>.n))
    %6   &($(n +<.n) $(n +>-.n) $(n +>+.n))
    %7   &($(n +<.n) $(n +>.n))
    %10  &($(n +<+.n) $(n +>.n))
    %11  |
    %12  |
    %mean  |
  ==
=/  dcs
  |=  n=*
  ^-  (list *)
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   =/  inf=*  +>+.n
         =/  r=(list *)  (weld $(n +<.n) $(n +>-.n))
         ?:  ?=(@ inf)  r
         ?.  =(0 +>.inf)  r
         [+<.inf r]
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
  ==
=/  chk
  |=  [n=@ud st=_state]
  ^-  @
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.st)
  =|  [cs=@ud cd=@ud cx=@ud ns=@ud nd=@ud na=@ud ss=@ud sd=@ud ys=@ud yd=@ud]
  |-
  ?~  ent
    ~&  [%run n %keys ~(wyt by code.long-ska.st) %code [cs cd cx] %need [ns nd na] %sure [ss sd] %nary [ys yd]]
    0
  =/  b=bell  b.i.ent
  =/  qw  (scc-of b calls.long-ska.st sccs.cache.st)
  =/  qc  (scc-of b calls.long-ska.st ~)
  =/  rw  (mule |.((compile-unary b -.qw [code jets calls]:long-ska.st jets-hot.st cache.st(sccs +.qw))))
  =/  rc  (mule |.((compile-unary b -.qc [code jets calls]:long-ska.st jets-hot.st =|(c=comp-cache c(sccs +.qc)))))
  ?.  &(?=(%& -.rw) ?=(%& -.rc))
    $(ent t.ent, cx +(cx))
  =/  same=?  =(-<.p.rw -<.p.rc)
  =/  cw  cache.p.rw
  =/  cc  cache.p.rc
  =/  dl=(list *)  (dcs `*`nomm.e.i.ent)
  =/  nq
    |-  ^-  [s=@ud d=@ud a=@ud t=@ud u=@ud]
    ?~  dl  [0 0 0 0 0]
    =/  r  $(dl t.dl)
    =/  c=bell  ;;(bell i.dl)
    =/  uw  (~(get by nary.cw) c)
    =/  uc  (~(get by nary.cc) c)
    =/  r1
      ?:  |(?=(~ uw) ?=(~ uc))  r(a +(a.r))
      ?:  =(`*`-.u.uw `*`-.u.uc)  r(s +(s.r))
      r(d +(d.r))
    ?:  =((~(get by sure.cw) c) (~(get by sure.cc) c))  r1(t +(t.r1))
    r1(u +(u.r1))
  =/  yl=(list [c=bell s=straight])  ~(tap by nary.cc)
  =/  yq
    |-  ^-  [s=@ud d=@ud]
    ?~  yl  [0 0]
    =/  r  $(yl t.yl)
    ?:  =(`s.i.yl (~(get by nary.cw) c.i.yl))  r(s +(s.r))
    r(d +(d.r))
  %=  $
    ent  t.ent
    cs   ?:(same +(cs) cs)
    cd   ?:(same cd +(cd))
    ns   (add ns s.nq)
    nd   (add nd d.nq)
    na   (add na a.nq)
    ss   (add ss t.nq)
    sd   (add sd u.nq)
    ys   (add ys s.yq)
    yd   (add yd d.yq)
  ==
=/  doc
  |=  st=_state
  ^-  @
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.st)
  =|  [df=@ud sm=@ud cr=@ud no=@ud]
  |-
  ?~  ent
    ~&  [%doc %differs df %same sm %crash cr %no-other-need no]
    0
  =/  b=bell  b.i.ent
  =/  dl=(list *)  (dcs `*`nomm.e.i.ent)
  ?.  (noh `*`nomm.e.i.ent)  $(ent t.ent)
  ?~  dl  $(ent t.ent)
  =/  c=bell  ;;(bell i.dl)
  =/  qw  (scc-of b calls.long-ska.st sccs.cache.st)
  ?:  (~(has in -.qw) c)  $(ent t.ent)
  =/  ca  cache.st(sccs +.qw)
  =/  uc  (~(get by nary.ca) c)
  ?~  uc  $(ent t.ent)
  =/  oth=(list [d=bell s=straight])
    (skip ~(tap by nary.ca) |=([d=bell s=straight] =(`*`-.s `*`-.u.uc)))
  ?~  oth  $(ent t.ent, no +(no))
  =/  rw  (mule |.((compile-unary b -.qw [code jets calls]:long-ska.st jets-hot.st ca)))
  =/  rd  (mule |.((compile-unary b -.qw [code jets calls]:long-ska.st jets-hot.st ca(nary (~(put by nary.ca) c s.i.oth)))))
  ?.  &(?=(%& -.rw) ?=(%& -.rd))  $(ent t.ent, cr +(cr))
  ?:  =(-<.p.rw -<.p.rd)  $(ent t.ent, sm +(sm))
  $(ent t.ent, df +(df))
=|  n=@ud
|-
?~  cmds
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.state)
  =/  hf=(list [b=bell e=code-entry])  (skim ent |=([b=bell e=code-entry] (noh `*`nomm.e)))
  =/  nar=*  nary.cache.state
  =/  nds=(list *)
    %-  zing
    %+  turn  hf
    |=  [b=bell e=code-entry]
    ^-  (list *)
    %+  turn  (dcs `*`nomm.e)
    |=  c=*
    =/  u  (~(get by ;;((map * *) nar)) c)
    ?~(u %absent -.u.u)
  =/  keys=@ud  (lent (skip hf |=([b=bell e=code-entry] =(~ (dcs `*`nomm.e)))))
  ~&  [%entries (lent ent) %hintfree (lent hf) %keys-with-direct-call keys %calls (lent nds) %hot0 =(~ jets-hot.state)]
  ~&  [%distinct-callee-needs ~(tap in (silt nds))]
  (doc state)
=^  p  ..poke  (poke [%full s.i.cmds ;;(^ f.i.cmds)])
=/  x  (chk n state)
$(cmds t.cmds, n +(n))
