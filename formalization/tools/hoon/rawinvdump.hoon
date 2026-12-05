::  rawinvdump.hoon (track O3, 2026-12-05): EVERY raw straight (before
::  +optimize) the compiler holds at the end of the registered corpus, as
::  nouns, for the check of the raw invariant of the optimizer's totality
::  (checks/Ska/RawInvRegCheck.lean: StInv, DInvR, ReadsIn of
::  Compiler.optTotal_of_inv).  mono.cache and nary.cache hold the straights
::  as +compiled-mono / +compiled-nary return them: +optimize runs on the way
::  out of +poke.  The case list is empty: run it through regport.py with the
::  spec of topopt.hoon, on the library of rawinvdump.py --lib (one print in
::  `finish` of +compile-scc-in):
::    rawinvdump.py --lib ../../../desk/lib/nock-compilation.hoon OUT/libi.hoon
::    regport.py rawinvdump.hoon OUT --set all --spec topopt.hoon --lib OUT/libi.hoon
::    heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/test.hoon SECS > OUT/out.txt
::    rawinvdump.py --dump OUT/out.txt > rawinvdump.txt
::  After the last poke, for every [b s] of mono.cache (kind 1) and nary.cache
::  (kind 0):
::    [%o3 %case i kind n-args (mug b) (mug s) ok]   ok: 1 when the pill's
::                                +optimize returns on s (under mule)
::    [%o3 %blk i (list [label blob])]   the blocks of s; every bell replaced
::                                by [[| ~] (mug bell) 0], every noun payload
::                                (the value of %imm, the formula of a hint,
::                                the product of %hcp / %hce, a memo key) by
::                                its mug: no clause of the invariant reads
::                                them but for equality (the keys of TrimBr)
::  and at the end [%o3 %total mono nary].
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  bm
  |=  a=bell
  ^-  bell
  [[| ~] [(mug a) 0]]
=/  bp
  |=  p=pole
  ^-  pole
  ?+  -.p  p
    %imm  p(n (mug n.p))
    %hsp  p(f (mug f.p))
    %hse  p(f (mug f.p))
    %hdp  p(f (mug f.p))
    %hde  p(f (mug f.p))
    %hmp  p(a (bm a.p), f (mug f.p))
    %hme  p(a (bm a.p), f (mug f.p))
    %hcp  p(n (mug n.p), f (mug f.p))
    %hce  p(n (mug n.p), f (mug f.p))
    %cal  p(a (bm a.p))
    %caf  p(a (bm a.p))
    %cam  p(a (bm a.p), k (mug k.p))
    %csl  p(a (bm a.p))
    %csf  p(a (bm a.p))
    %csm  p(a (bm a.p), k (mug k.p))
  ==
=/  bt
  |=  t=termin
  ^-  termin
  ?+  -.t  t
    %jmp  t(a (bm a.t))
    %jmf  t(a (bm a.t))
    %jsp  t(a (bm a.t))
    %jsf  t(a (bm a.t))
  ==
=/  bs
  |=  m=(map @uwoo blob)
  ^-  (list [@uwoo blob])
  %+  turn  ~(tap by m)
  |=  [k=@uwoo b=blob]
  [k b(body (turn body.b bp), fin (bt fin.b))]
|-
?~  cmds
  =/  mon=(list [bell straight])  ~(tap by mono.cache.state)
  =/  nar=(list [bell straight])  ~(tap by nary.cache.state)
  =/  all=(list [k=@ud b=bell s=straight])
    %+  weld
      (turn mon |=([b=bell s=straight] [1 b s]))
    (turn nar |=([b=bell s=straight] [0 b s]))
  =|  i=@ud
  |-
  ?~  all
    ~&  [%o3 %total (lent mon) (lent nar)]
    0
  =/  s=straight  s.i.all
  =/  r  (mule |.((optimize s)))
  =/  ok=@ud  ?:(?=(%| -.r) 0 1)
  ~&  ^-(* [%o3 %case i k.i.all n-args.s (mug b.i.all) (mug s) ok])
  ~&  ^-(* [%o3 %blk i (bs blocks.s)])
  $(all t.all, i +(i))
=^  p  ..poke  (poke ovo.i.cmds)
$(cmds t.cmds)
