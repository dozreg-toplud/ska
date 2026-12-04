::  optringdump.hoon (track O1, 2026-12-05): the ringed straights of the
::  registered corpus as NOUNS, with what the pill's +optimize makes of them,
::  for the model check checks/Ska/OptRingCheck.lean (statement (M): the model
::  Opt.optimizeF commutes with ring erasure on uniform straights).  The case
::  list is empty: run it through regport.py with the spec of topopt.hoon:
::    regport.py optringdump.hoon OUT --set all --spec topopt.hoon
::    heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/test.hoon SECS
::    optringdump.py OUT/out.txt > checks/Ska/OptRingData.lean
::  After the last poke, for every straight s of mono.cache and nary.cache
::  that has a ring op (%caf %csf %jmf %jsf) and whose blocks, with every bell
::  replaced by [[| ~] (mug bell) 0], jam to at most `lim` bytes:
::    [%o1 %case i %nargs n-args %size bytes]
::    [%o1 %in i (list [label blob])]         the blocks of s, bells replaced
::    [%o1 %out i (list [label blob-out])]    those of (optimize s), the same
::  and at the end [%o1 %total straights ringed printed].
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  lim=@ud  1.500
=/  bm
  |=  a=bell
  ^-  bell
  [[| ~] [(mug a) 0]]
=/  bp
  |=  p=pole
  ^-  pole
  ?+  -.p  p
    %hmp  p(a (bm a.p))
    %hme  p(a (bm a.p))
    %cal  p(a (bm a.p))
    %caf  p(a (bm a.p))
    %cam  p(a (bm a.p))
    %csl  p(a (bm a.p))
    %csf  p(a (bm a.p))
    %csm  p(a (bm a.p))
  ==
=/  bt
  |=  t=termin-out
  ^-  termin-out
  ?+  -.t  t
    %jmp  t(a (bm a.t))
    %jmf  t(a (bm a.t))
    %jsp  t(a (bm a.t))
    %jsf  t(a (bm a.t))
  ==
=/  bs
  |=  m=(map @uwoo blob-out)
  ^-  (list [@uwoo blob-out])
  %+  turn  ~(tap by m)
  |=  [k=@uwoo b=blob-out]
  [k b(body (turn body.b bp), fin (bt fin.b))]
=/  hr
  |=  s=straight
  ^-  ?
  %+  lien  ~(val by blocks.s)
  |=  b=blob
  ?|  ?=(?(%jmf %jsf) -.fin.b)
      (lien body.b |=(p=pole ?=(?(%caf %csf) -.p)))
  ==
|-
?~  cmds
  =/  all=(list straight)
    (weld ~(val by mono.cache.state) ~(val by nary.cache.state))
  =|  [i=@ud n=@ud r=@ud]
  |-
  ?~  all
    ~&  [%o1 %total n r i]
    0
  =.  n  +(n)
  ?.  (hr i.all)  $(all t.all)
  =.  r  +(r)
  =/  in  (bs `(map @uwoo blob-out)`blocks.i.all)
  =/  sz  (met 3 (jam in))
  ?:  (gth sz lim)  $(all t.all)
  =/  out  (bs blocks:(optimize i.all))
  ~&  [%o1 %case i %nargs n-args.i.all %size sz]
  ~&  [%o1 %in i `*`in]
  ~&  [%o1 %out i `*`out]
  $(all t.all, i +(i))
=^  p  ..poke  (poke ovo.i.cmds)
$(cmds t.cmds)
