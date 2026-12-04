::  topreg.hoon (track X5, 2026-12-04): topclass.hoon's %sc, %scm and %nk on a
::  state with REGISTERED cores (run with runhoonreg.sh, as regcorpus.py's
::  driver: the boot poke of hoon.hoon registers its layers, then gates of
::  hoon.hoon are poked through their arms on an unknown sample).  Each case
::  runs the parts of a %full: +ska-poke, +scc-of of the root (the state is
::  then a `UnaryRun` pair, cold at the root: %scm there, not at %boot), then
::  +compiled-mono; then %sc and %nk at up to 12 compiled keys of the state.
::  The sets are as in topclass.hoon, %all and the keys outside the SCC taken
::  among the first 40 compiled keys (keys of nary.cache or mono.cache).
::  Rows [runs returned optbad diff sccs keys cold]; %nk [ret runs returned same].
=/  hc  ..ride
=/  bus=sock  [[| &] [0 hc]]
=/  cases=(list [nam=@tas bus=sock fol=*])
  :~  [%boot [& 0] hoon-fol]
      [%dec bus =>([s=*@ hc] !=((dec s)))]
      [%add bus =>([s=*[@ @] hc] !=((add s)))]
      [%sub bus =>([s=*[@ @] hc] !=((sub s)))]
      [%mul bus =>([s=*[@ @] hc] !=((mul s)))]
      [%lent bus =>([s=*(list) hc] !=((lent s)))]
      [%flop bus =>([s=*(list) hc] !=((flop s)))]
      [%weld bus =>([s=*[(list) (list)] hc] !=((weld s)))]
      [%sum bus =>([s=*(list @) hc] !=((roll s add)))]
      [%arms bus =>([s=*[a=(list) b=@ c=@] hc] !=((mul (lent a.s) (add b.s c.s))))]
  ==
=/  optok
  |=  s=straight
  ^-  ?
  =/  r  (mule |.((optimize s)))
  ?=(%& -.r)
=/  nbad
  |=  [ca=comp-cache r=[[straight (map bell straight)] cache=comp-cache]]
  ^-  @ud
  =/  fresh
    |=  [old=(map bell straight) now=(map bell straight)]
    ^-  (list straight)
    %+  murn  ~(tap by now)
    |=  [p=bell q=straight]
    ?:  =(`q (~(get by old) p))  ~
    `q
  =/  ss=(list straight)
    ;:  weld
      ~[-<.r]
      ~(val by ->.r)
      (fresh nary.ca nary.cache.r)
      (fresh mono.ca mono.cache.r)
    ==
  (lent (skip ss optok))
=/  keysok
  |=  [cod=_code:*long-ska c=comp-cache]
  ^-  ?
  ?&  =(~(key by `(map * *)`sure.c) ~(key by `(map * *)`nary.c))
      (levy ~(tap in ~(key by inl.c)) ~(has by cod))
      (levy ~(tap in ~(key by nary.c)) ~(has by cod))
  ==
=/  add6
  |=  [a=(list @ud) b=(list @ud)]
  ^-  (list @ud)
  ?~  a  b
  ?~  b  a
  [(add i.a i.b) $(a t.a, b t.b)]
=/  vary
  |=  [st=_state ks=(list bell) b=bell scc=(set bell) ca0=comp-cache acc=(map @tas (list @ud))]
  ^+  acc
  =/  cod  code.long-ska.st
  =/  ls  [code jets calls]:long-ska.st
  =/  oth=(list bell)  (skip ks |=(k=bell (~(has in scc) k)))
  =/  rw  (mule |.((compile-unary b scc ls jets-hot.st ca0)))
  =/  vars=(list [t=@tas s=(set bell)])
    :~  [%true scc]
        [%nil ~]
        [%self (sy ~[b])]
        [%all (sy ks)]
        [%oth ?~(oth scc (sy ~[i.oth]))]
        [%last ?~(oth scc (sy ~[(rear oth)]))]
        [%plus ?~(oth scc (~(put in scc) i.oth))]
    ==
  |-  ^+  acc
  ?~  vars  acc
  ?:  &(!=(%true t.i.vars) =(scc s.i.vars))  $(vars t.vars)
  =/  ru  (mule |.((compile-unary b s.i.vars ls jets-hot.st ca0)))
  =/  row=(list @ud)
    ?.  ?=(%& -.ru)  ~[1 0 0 0 0 0 0]
    =/  nb  (nbad ca0 p.ru)
    =/  df=?  ?.(?=(%& -.rw) & !=(-<.p.rw -<.p.ru))
    =/  sm=?  !=(sccs.cache.p.ru sccs.ca0)
    =/  ko=?  (keysok cod cache.p.ru)
    =/  cold=?  !=(nary.cache.p.ru nary.ca0)
    ~?  (gth nb 0)  [%optbad t.i.vars (mug b) nb]
    ~[1 1 ?:((gth nb 0) 1 0) ?:(df 1 0) ?:(sm 1 0) ?:(ko 0 1) ?:(cold 1 0)]
  ~?  ?=(%| -.ru)  [%crash t.i.vars (mug b) ?=(%& -.rw)]
  $(vars t.vars, acc (~(put by acc) t.i.vars (add6 (~(gut by acc) t.i.vars ~) row)))
=/  fold
  |=  [m=(map @tas (list @ud)) a=(map @tas (list @ud))]
  ^+  a
  (~(rep by m) |=([[t=@tas r=(list @ud)] a=_a] (~(put by a) t (add6 (~(gut by a) t ~) r))))
=/  comped
  |=  st=_state
  ^-  (list bell)
  (scag 40 ~(tap in (~(uni in ~(key by nary.cache.st)) ~(key by mono.cache.st))))
=|  tsc=(map @tas (list @ud))
=|  tscm=(map @tas (list @ud))
=|  tnk=(list @ud)
|-
?~  cases
  ~&  [%done %sc ~(tap by tsc) %scm ~(tap by tscm) %nk tnk]
  0
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [bus.i.cases ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=/  scm=(map @tas (list @ud))
  ?:  =(%boot nam.i.cases)  ~
  (vary state (comped state) func scc cache.state ~)
=^  raw=straight  cache.state  (compiled-mono func scc)
=/  st  state
=/  ks=(list bell)  (comped st)
=/  kk=(list bell)  (scag 12 ks)
=/  sc=(map @tas (list @ud))
  =|  acc=(map @tas (list @ud))
  |-  ^+  acc
  ?~  kk  acc
  =/  qw  (scc-of i.kk calls.long-ska.st sccs.cache.st)
  $(kk t.kk, acc (vary st ks i.kk -.qw cache.st(sccs +.qw) acc))
=/  nk=(list @ud)
  =/  nb=bell  [[& 42] [0 1]]
  ?:  (~(has by code.long-ska.st) nb)  ~[0 0 0 0]
  =/  qn  (mule |.((scc-of nb calls.long-ska.st sccs.cache.st)))
  ?.  ?=(%& -.qn)  ~[0 0 0 0]
  =/  can=comp-cache  cache.st(sccs +.p.qn)
  =/  ls  [code jets calls]:long-ska.st
  =/  l=(list bell)  kk
  =/  acc=(list @ud)  ~[1 0 0 0]
  |-  ^+  acc
  ?~  l  acc
  =/  b=bell  i.l
  =/  qw  (scc-of b calls.long-ska.st sccs.cache.st)
  =/  rw  (mule |.((compile-unary b -.qw ls jets-hot.st cache.st(sccs +.qw))))
  =/  q2  (scc-of b calls.long-ska.st sccs.can)
  =/  rn  (mule |.((compile-unary b -.q2 ls jets-hot.st can(sccs +.q2))))
  =/  ret=?  ?=(%& -.rn)
  =/  sam=?
    ?.  ?=(%& -.rn)  |
    ?.  ?=(%& -.rw)  |
    &(=(-.p.rn -.p.rw) =(nary.cache.p.rn nary.cache.p.rw))
  $(l t.l, acc (add6 acc ~[0 1 ?:(ret 1 0) ?:(sam 1 0)]))
~&  ^-  *
    :*  %case  nam.i.cases  %keys  ~(wyt by code.long-ska.st)  %cole  ~(wyt by call.cole.jets.long-ska.st)
        %ringroot  (~(has by call.cole.jets.long-ska.st) func)  %hot0  =(~ jets-hot.st)
        %scm  ~(tap by scm)  %sc  ~(tap by sc)  %nk  nk
    ==
$(cases t.cases, tsc (fold sc tsc), tscm (fold scm tscm), tnk (add6 tnk nk))
