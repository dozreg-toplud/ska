::  topopt.hoon (track X6, 2026-12-04): `hO : OptRing` (lemmas/Glue/PokeOnR.lean)
::  on REAL ringed code.  The case list is empty: run it through regport.py,
::  which puts the registered corpus in it (the boot poke of hoon.hoon, then
::  gates poked through their arms):
::    regport.py topopt.hoon OUT --set all; heavy.sh 4G env
::    RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/test.hoon SECS
::  After the last poke, on every straight s of nary.cache and mono.cache:
::    %ring   s has a ring op (%caf %csf %jmf %jsf);
::    %uni    RingUniform s: one ring (or none) per callee (optring.hoon's uni);
::    s0 = er s, the ring-erased twin (RingSameN s s0, s0 has no ring);
::    %crash  +optimize crashes on s or on s0 (under mule), %one on one only;
::    %same   OptRing's conclusion: ero (optimize s) = ero (optimize s0),
::            the whole straight-out (need, n-args, blocks) compared;
::    %alt    the same against rs 1 s0 (a ring /x 2 at every callee: a second
::            ringed twin, uniform, RingSameN to s);
::    %chg    +optimize changes s: the count of blocks, of ops, or of ring
::            ops differs between s and optimize s;
::    %rchg   the count of ring ops differs (the optimizer moved a ring op).
::  Printed: per failing straight a line [%bad ..]; the totals over all
::  straights and over those with a ring.
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  ep
  |=  p=pole
  ^-  pole
  ?+  -.p  p
    %caf  [%cal a.p v.p d.p]
    %csf  [%csl a.p s.p d.p]
  ==
=/  et
  |=  t=termin
  ^-  termin
  ?+  -.t  t
    %jmf  [%jmp a.t v.t]
    %jsf  [%jsp a.t s.t]
  ==
=/  eto
  |=  t=termin-out
  ^-  termin-out
  ?+  -.t  t
    %jmf  [%jmp a.t v.t]
    %jsf  [%jsp a.t s.t]
  ==
=/  er
  |=  s=straight
  ^-  straight
  s(blocks (~(run by blocks.s) |=(b=blob b(body (turn body.b ep), fin (et fin.b)))))
=/  ero
  |=  s=straight-out
  ^-  straight-out
  s(blocks (~(run by blocks.s) |=(b=blob-out b(body (turn body.b ep), fin (eto fin.b)))))
=/  rp
  |=  p=pole
  ^-  pole
  ?+  -.p  p
    %cal  [%caf a.p v.p d.p [/x 2]]
    %csl  [%csf a.p s.p d.p [/x 2]]
  ==
=/  rt
  |=  t=termin
  ^-  termin
  ?+  -.t  t
    %jmp  [%jmf a.t v.t [/x 2]]
    %jsp  [%jsf a.t s.t [/x 2]]
  ==
=/  rs
  |=  s=straight
  ^-  straight
  s(blocks (~(run by blocks.s) |=(b=blob b(body (turn body.b rp), fin (rt fin.b)))))
=/  hr
  |=  s=straight
  ^-  ?
  %+  lien  ~(val by blocks.s)
  |=  b=blob
  ?|  ?=(?(%jmf %jsf) -.fin.b)
      (lien body.b |=(p=pole ?=(?(%caf %csf) -.p)))
  ==
=/  uni
  |=  s=straight
  ^-  ?
  =/  m=(jug bell (unit ring))
    %+  roll  ~(val by blocks.s)
    |=  [b=blob acc=(jug bell (unit ring))]
    =.  acc
      %+  roll  body.b
      |=  [p=pole acc=_acc]
      ?+  -.p  acc
        %cal  (~(put ju acc) a.p ~)
        %caf  (~(put ju acc) a.p `n.p)
        %csl  (~(put ju acc) a.p ~)
        %csf  (~(put ju acc) a.p `n.p)
      ==
    ?+  -.fin.b  acc
      %jmp  (~(put ju acc) a.fin.b ~)
      %jmf  (~(put ju acc) a.fin.b `n.fin.b)
      %jsp  (~(put ju acc) a.fin.b ~)
      %jsf  (~(put ju acc) a.fin.b `n.fin.b)
    ==
  (levy ~(val by m) |=(x=(set (unit ring)) =(1 ~(wyt in x))))
::  [blocks ops ring-ops] of a raw and of an optimized straight
=/  cnt
  |=  s=straight
  ^-  [@ud @ud @ud]
  %+  roll  ~(val by blocks.s)
  |=  [b=blob a=[@ud @ud @ud]]
  =/  r=@ud  (lent (skim body.b |=(p=pole ?=(?(%caf %csf) -.p))))
  =?  r  ?=(?(%jmf %jsf) -.fin.b)  +(r)
  [+(-.a) (add +<.a (lent body.b)) (add +>.a r)]
=/  cno
  |=  s=straight-out
  ^-  [@ud @ud @ud]
  %+  roll  ~(val by blocks.s)
  |=  [b=blob-out a=[@ud @ud @ud]]
  =/  r=@ud  (lent (skim body.b |=(p=pole ?=(?(%caf %csf) -.p))))
  =?  r  ?=(?(%jmf %jsf) -.fin.b)  +(r)
  [+(-.a) (add +<.a (lent body.b)) (add +>.a r)]
::  the columns of one straight: ring uni crash one same alt chg rchg
=/  one
  |=  [k=[bell ?] s=straight]
  ^-  (list @ud)
  =/  rg=?  (hr s)
  =/  un=?  (uni s)
  =/  s0  (er s)
  =/  r  (mule |.((optimize s)))
  =/  r0  (mule |.((optimize s0)))
  =/  r1  (mule |.((optimize (rs s0))))
  =/  cr=?  |(?=(%| -.r) ?=(%| -.r0) ?=(%| -.r1))
  =/  on=?  ?|  !=(?=(%| -.r) ?=(%| -.r0))
                !=(?=(%| -.r) ?=(%| -.r1))
            ==
  =/  sm=?  ?.  &(?=(%& -.r) ?=(%& -.r0))  &
            =((ero p.r) (ero p.r0))
  =/  al=?  ?.  &(?=(%& -.r) ?=(%& -.r1))  &
            =((ero p.r) (ero p.r1))
  =/  ch=?  ?.(?=(%& -.r) | !=((cnt s) (cno p.r)))
  =/  rc=?  ?.(?=(%& -.r) | !=(+>:(cnt s) +>:(cno p.r)))
  ~?  |(on !sm !al &(rg !un))
    [%bad (mug -.k) +.k %ring rg %uni un %one on %same sm %alt al]
  %+  turn  `(list ?)`~[rg un cr on sm al ch rc]
  |=(f=? ?:(f 1 0))
=/  add8
  |=  [a=(list @ud) b=(list @ud)]
  ^-  (list @ud)
  ?~  a  b
  ?~  b  a
  [(add i.a i.b) $(a t.a, b t.b)]
|-
?~  cmds
  =/  all=(list [k=[bell ?] s=straight])
    %+  weld
      (turn ~(tap by mono.cache.state) |=([b=bell s=straight] [[b &] s]))
    (turn ~(tap by nary.cache.state) |=([b=bell s=straight] [[b |] s]))
  =|  [tot=(list @ud) tor=(list @ud)]
  |-
  ?~  all
    ~&  [%x6opt %straights %ring-uni-crash-one-same-alt-chg-rchg %all tot %ringed tor]
    0
  =/  row  (one i.all)
  $(all t.all, tot (add8 tot row), tor ?:(=(1 -.row) (add8 tor row) tor))
=^  p  ..poke  (poke ovo.i.cmds)
$(cmds t.cmds)
