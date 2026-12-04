::  topclass.hoon (track X5, 2026-12-04): the top hypotheses of `full17_top`
::  that are asked at a class LARGER than the pairs (state, bell) a poke opens,
::  run on the pill's arms at states inside the class that no poke reaches.
::  The pokes are those of direoff.hoon (31: %full, %fast, %dire at keys).
::  After each poke, on the reached state `st`:
::    %sc   hD.unaryKeeps (`UnaryKeeps ArP OptTotal (UnaryRun ArP)`): the set
::          `sc` of +compile-unary is ANY set there.  At every key b (at most
::          12), after +scc-of b (a `UnaryRun` pair), +compile-unary b sc with
::          sc: %true the SCC, %nil ~, %self {b}, %all every key, %oth one key
::          outside the SCC, %last another one, %plus the SCC and one key
::          outside.  %scm: the same at the state of a %full after +ska-poke
::          and +scc-of, at each NEW key as the root (the cache before the
::          poke with the table after it; the real root is one of them).
::          Per tag [runs returned optbad diff sccs keys cold]: optbad
::          = runs where +optimize CRASHES on the straight, on a straight of
::          the n-ary map, or on a new or changed straight of nary.cache or
::          mono.cache (a refutation of the pill half of the field); diff =
::          the straight is not the one at %true; sccs = sccs.cache moved;
::          keys = a key of nary.cache, sure.cache or inl.cache is no key of
::          code, or sure and nary differ in keys; cold = nary.cache grew
::          (the compile really ran).
::    %nk   hA (`CalleeNeedsAlloc (UnaryRunAt ArP)`): a state of `UnaryRunAt`
::          is a reached state after +scc-of of ANY bell.  +scc-of at a bell
::          that is no key (it returns: [ret]), then at every key, from that
::          cache, +compile-unary at the key's SCC: [runs returned same]
::          (same = straight, n-ary map and nary.cache as from the poke's
::          own cache after +scc-of of the key).  The run of the key asserts
::          +need-ord-alloc-regs at every callee need it reads, so "returned"
::          is the conclusion of hA.
::    %mid  hA at the state of a %full between +ska-poke and +scc-of, at keys
::          other than the root: the cache before the poke with the table
::          after it, +scc-of at each NEW key k (the root is one of them),
::          then +compile-unary at every key that has an sccs.cache entry
::          there: [cands runs returned].
::  Last line [%done ..] with the sums.
=/  fk=*
  !=
  =>  ~
  =<  a
  ~%  %k  ~  ~
  |%
  ++  a  42
  --
=/  fc=*
  !=
  =>  ~
  =<  b
  ~%  %c  ~  ~
  |%
  ++  a  42
  ++  b  [a 3]
  --
=/  fw=*   [6 [0 6] [0 23] 2 [10 [6 1 0] 0 1] 0 10]
=/  fm2=*  [6 [0 7] [0 22] 2 [10 [7 1 0] 0 1] 0 10]
=/  fid=*  [8 [2 [10 [6 1 0] 0 1] 0 10] 1 fm2]
=/  dec=*  [8 [1 0] 8 [1 6 [5 [0 30] 4 0 6] [0 6] 9 2 10 [6 4 0 6] 0 1] 9 2 0 1]
=/  even=*  [6 [5 [1 0] 0 6] [1 0] 6 [5 [1 1] 0 6] [1 1] 9 2 10 [6 8 [9 2 10 [6 0 14] 0 7] 9 2 0 1] 0 1]
=/  ma=*  [6 [3 [0 3]] [9 5 [10 [3 [0 7]] [0 1]]] [1 0]]
=/  mb=*  [6 [3 [0 3]] [9 4 [10 [3 [0 7]] [0 1]]] [1 1]]
=/  mc=*  [6 [3 [0 3]] [8 [9 5 [10 [3 [0 7]] [0 1]]] [9 4 [10 [3 [0 15]] [0 3]]]] [1 2]]
=/  tmm=sock  [& [[ma mb] [1 2 3 4 5 6 0]]]
=/  tmc=sock  [& [[mc mb] [1 2 3 4 5 6 0]]]
=/  cmds=(list $%([%f s=* f=*] [%d k=@ m=?] [%a r=? p=(list [path sock])]))
  :~  [%f 0 fk]
      [%f 0 [4 0 1]]
      [%f 0 fc]
      [%f [0 [fid [fw fm2]]] [0 0]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a | ~[[/mm tmm]]]
      [%f 7 dec]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%d 0 &]
      [%d 1 |]
      [%f 0 fc]
      [%f [0 [fid [fw fm2]]] fid]
      [%f [even [5 0]] [9 2 0 1]]
      [%a & ~[[/mm tmm]]]
      [%d 2 &]
      [%f [[ma mb] [9 8 7 0]] [9 5 [0 1]]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%f 9 [6 [5 [0 1] 1 0] [1 0] 0 0]]
      [%d 3 |]
      [%f 3 [11 1.886.217.588 [1 0]]]
      [%a | ~[[/mc tmc]]]
      [%d 5 &]
      [%f [0 [fw fm2]] [2 [0 1] 0 2]]
      [%d 4 &]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a & ~]
      [%a | ~[[/mm tmm]]]
      [%d 6 |]
      [%f 0 fc]
      [%a | ~[[/mc tmc]]]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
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
=|  n=@ud
=|  tsc=(map @tas (list @ud))
=|  tscm=(map @tas (list @ud))
=|  tnk=(list @ud)
=|  tmid=(list @ud)
=|  prev=comp-cache
=|  pcod=_code:*long-ska
|-
?~  cmds
  ~&  [%done %pokes n %sc ~(tap by tsc) %scm ~(tap by tscm) %nk tnk %mid tmid]
  0
=/  c  i.cmds
=/  ovo=*
  ?-    -.c
      %f  [%full s.c ;;(^ f.c)]
      %a  [%fast r.c p.c]
      %d
    =/  ks=(list bell)  ~(tap in ~(key by code.long-ska.state))
    [%dire (snag (mod k.c (lent ks)) ks) m.c]
  ==
=^  p  ..poke  (poke ovo)
=/  st  state
=/  cod  code.long-ska.st
=/  ls  [code jets calls]:long-ska.st
=/  ks=(list bell)  ~(tap in ~(key by cod))
=/  kk=(list bell)  (scag 12 ks)
::  %sc
=/  vary
  |=  [b=bell scc=(set bell) ca0=comp-cache acc=(map @tas (list @ud))]
  ^+  acc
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
    ~?  (gth nb 0)  [%optbad n t.i.vars (mug b) nb]
    ~[1 1 ?:((gth nb 0) 1 0) ?:(df 1 0) ?:(sm 1 0) ?:(ko 0 1) ?:(cold 1 0)]
  $(vars t.vars, acc (~(put by acc) t.i.vars (add6 (~(gut by acc) t.i.vars ~) row)))
=/  sc=(map @tas (list @ud))
  =|  acc=(map @tas (list @ud))
  |-  ^+  acc
  ?~  kk  acc
  =/  qw  (scc-of i.kk calls.long-ska.st sccs.cache.st)
  $(kk t.kk, acc (vary i.kk -.qw cache.st(sccs +.qw) acc))
::  %scm: the same at the state of a %full after +ska-poke and +scc-of, at
::  each new key as the root
=/  scm=(map @tas (list @ud))
  ?.  ?=(%f -.c)  ~
  =/  cands=(list bell)  (skip ks |=(k=bell (~(has by pcod) k)))
  =|  acc=(map @tas (list @ud))
  |-  ^+  acc
  ?~  cands  acc
  =/  qk  (scc-of i.cands calls.long-ska.st sccs.prev)
  $(cands t.cands, acc (vary i.cands -.qk prev(sccs +.qk) acc))
::  %nk
=/  nk=(list @ud)
  =/  nb=bell  [[& 42] [0 1]]
  ?:  (~(has by cod) nb)  ~[0 0 0 0]
  =/  qn  (mule |.((scc-of nb calls.long-ska.st sccs.cache.st)))
  ?.  ?=(%& -.qn)  ~[0 0 0 0]
  =/  can=comp-cache  cache.st(sccs +.p.qn)
  =/  l=(list bell)  ks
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
  ~?  !=(?=(%& -.rw) ret)  [%nkdiff n (mug b) ?=(%& -.rw) ret]
  $(l t.l, acc (add6 acc ~[0 1 ?:(ret 1 0) ?:(sam 1 0)]))
::  %mid
=/  mid=(list @ud)
  ?.  ?=(%f -.c)  ~[0 0 0]
  =/  cands=(list bell)  (skip ks |=(k=bell (~(has by pcod) k)))
  =/  acc=(list @ud)  ~[0 0 0]
  |-  ^+  acc
  ?~  cands  acc
  =/  qk  (scc-of i.cands calls.long-ska.st sccs.prev)
  =/  cam=comp-cache  prev(sccs +.qk)
  =/  l=(list bell)  (skim ks |=(k=bell (~(has by sccs.cam) k)))
  =.  acc  (add6 acc ~[1 0 0])
  =.  acc
    |-  ^+  acc
    ?~  l  acc
    =/  b=bell  i.l
    =/  rm  (mule |.((compile-unary b (~(got by sccs.cam) b) ls jets-hot.st cam)))
    ~?  ?=(%| -.rm)  [%midcrash n (mug i.cands) (mug b)]
    $(l t.l, acc (add6 acc ~[0 1 ?:(?=(%& -.rm) 1 0)]))
  $(cands t.cands)
~&  [%n n -.c %keys (lent ks) %sc ~(tap by sc) %scm ~(tap by scm) %nk nk %mid mid]
%=  $
  cmds  t.cmds
  n     +(n)
  tsc   (~(rep by sc) |=([[t=@tas r=(list @ud)] a=_tsc] (~(put by a) t (add6 (~(gut by a) t ~) r))))
  tscm  (~(rep by scm) |=([[t=@tas r=(list @ud)] a=_tscm] (~(put by a) t (add6 (~(gut by a) t ~) r))))
  tnk   (add6 tnk nk)
  tmid  (add6 tmid mid)
  prev  cache.st
  pcod  cod
==
