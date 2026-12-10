::  usage: on the ship, +ska!soft-kern   (track RN1, 2026-12-10: the driver of tools/hoon/softrun.py on one gate: the gate is poked on an unknown subject, and the n-ary and the whole-subject code of each new bell run against +mink on 48 subjects; a line [%xdiff ..] with [%xdetail sample mink ska] per difference, [%xt name mug runs skip nosplit differ-nary differ-mono products] per bell, [%xdone differences] last)
/+  nc=nock-compilation
:-  %say  |=  *  :-  %noun
=>  nc
=/  cases=(list [nam=@tas gat=*])
  :~
      :-  %c1  =>  ~  !:  |=(s=[i=@ j=* k=*] =/(lop |=(s=[i=@ j=* k=*] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))) =/(t=[i=@ j=* k=*] ?:(.=(k.s 0) s [i.s k.s j.s]) (lop [.+(i.t) j.t k.t]))))
  ==

=/  aa=(list *)  ~[0 9 8 5 [1 2] [[1 2] 3] [1 [2 3]] [[1 2] [3 4]]]
=/  nn=(list *)  ~[0 8 9 7]
=/  pair
  |=  f=$-([* *] *)
  ^-  (list *)
  =|  out=(list *)
  =/  ns  nn
  |-  ^-  (list *)
  ?~  ns  (flop out)
  =/  xs  aa
  |-  ^-  (list *)
  ?~  xs  ^$(ns t.ns)
  $(xs t.xs, out [(f i.ns i.xs) out])
=/  trip=(list *)
  =|  out=(list *)
  =/  ns  nn
  |-  ^-  (list *)
  ?~  ns  (flop out)
  =/  xs  aa
  |-  ^-  (list *)
  ?~  xs  ^$(ns t.ns)
  =/  ys  aa
  |-  ^-  (list *)
  ?~  ys  ^$(xs t.xs)
  $(ys t.ys, out [[i.ns i.xs i.ys] out])
=/  pool=(list *)
  ;:  weld
    aa
    (pair |=([n=* x=*] [n x]))
    trip
    (pair |=([n=* x=*] [n [x x] [[1 2] x]]))
    (pair |=([n=* x=*] [n [[3 4] x] [x 5 6]]))
  ==
=/  quad=(list *)
  =/  dd=(list *)  ~[3 [1 2] [1 2 3 4 5 6 7 8] [[1 2] [3 4] [5 6] [7 8] 9]]
  =/  cc=(list *)  ~[0 [1 0] [1 2 0] [[1 2] [3 4] 5 0]]
  =|  out=(list *)
  =/  cs  cc
  |-  ^-  (list *)
  ?~  cs  (flop out)
  =/  as  dd
  |-  ^-  (list *)
  ?~  as  ^$(cs t.cs)
  =/  bs  dd
  |-  ^-  (list *)
  ?~  bs  ^$(as t.as)
  =/  ds  dd
  |-  ^-  (list *)
  ?~  ds  ^$(bs t.bs)
  $(ds t.ds, out [[[i.as i.bs] [i.cs i.ds]] out])
=/  pool=(list *)  (weld pool `(list *)`~)
=/  np=@ud  (lent pool)
::  the unknown leaves of a cape
=/  holes
  |=  cape=*
  ^-  @ud
  ?:  =(cape &)  0
  ?:  =(cape |)  1
  ?@  cape  0
  (add $(cape -.cape) $(cape +.cape))
::  a subject that fits the sock: the known parts, and pool nouns at the unknown leaves
::  (the first of several unknown leaves is one of the counters `nn` four times in six)
=/  fill
  |=  [cape=* data=* idx=@ud many=?]
  ^-  *
  =/  k=@ud  0
  =<  -
  |-  ^-  [* @ud]
  ?:  =(cape &)  [data k]
  ?:  |(=(cape |) ?=(@ cape))
    ?:  &(many =(0 k) (lth (mod idx 6) 4))  [(snag (mod idx 4) nn) +(k)]
    [(snag (mod (add idx (mul k (add 37 (mul 11 idx)))) np) pool) +(k)]
  =/  h  $(cape -.cape, data ?@(data 0 -.data))
  =/  t  $(cape +.cape, data ?@(data 0 +.data), k +.h)
  [[-.h -.t] +.t]
::  `split` of Ska/Contract.lean
=/  split
  |=  [ned=* s=*]
  ^-  (unit (list *))
  ?@  ned  ~
  ?:  =([%none ~] ned)  `~
  ?:  =([%this ~] ned)  `~[s]
  ?@  s  ~
  ?:  ?=(%both -.ned)
    ?@  +.ned  ~
    =/  a  $(ned +<.ned, s -.s)
    ?~  a  ~
    =/  b  $(ned +>.ned, s +.s)
    ?~  b  ~
    `[s (weld u.a u.b)]
  =/  a  $(ned -.ned, s -.s)
  ?~  a  ~
  =/  b  $(ned +.ned, s +.s)
  ?~  b  ~
  `(weld u.a u.b)
::  Nock with fuel: [~ u] a crash (u is not 0) or out of fuel (u is 0), [[~ p] u] a product
=/  fnock
  |=  [s=* f=* u=@ud]
  ^-  [r=(unit *) u=@ud]
  =*  loop  $
  ?:  =(0 u)  [~ 0]
  =.  u  (dec u)
  =/  boom=[r=(unit *) u=@ud]  [~ +(u)]
  ?@  f  boom
  ?^  -.f
    =/  a  loop(f -.f)
    ?~  r.a  a
    =/  b  loop(f +.f, u u.a)
    ?~  r.b  b
    [`[u.r.a u.r.b] u.b]
  =/  op=@  -.f
  =/  ar=*  +.f
  ?:  =(0 op)
    ?^  ar  boom
    ?:  =(0 ar)  boom
    =/  ax=@  ar
    |-  ^-  [r=(unit *) u=@ud]
    ?:  =(1 ax)  [`s u]
    ?@  s  boom
    ?:  =(2 (cap ax))  $(ax (mas ax), s -.s)
    $(ax (mas ax), s +.s)
  ?:  =(1 op)  [`ar u]
  ?:  =(2 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    =/  b  loop(f +.ar, u u.a)
    ?~  r.b  b
    loop(s u.r.a, f u.r.b, u u.b)
  ?:  =(3 op)
    =/  a  loop(f ar)
    ?~  r.a  a
    [`.?(u.r.a) u.a]
  ?:  =(4 op)
    =/  a  loop(f ar)
    ?~  r.a  a
    ?^  u.r.a  boom
    [`+(u.r.a) u.a]
  ?:  =(5 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    =/  b  loop(f +.ar, u u.a)
    ?~  r.b  b
    [`=(u.r.a u.r.b) u.b]
  ?:  =(6 op)
    ?@  ar  boom
    ?@  +.ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    ?:  =(0 u.r.a)  loop(f +<.ar, u u.a)
    ?:  =(1 u.r.a)  loop(f +>.ar, u u.a)
    boom
  ?:  =(7 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    loop(s u.r.a, f +.ar, u u.a)
  ?:  =(8 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    loop(s [u.r.a s], f +.ar, u u.a)
  ?:  =(9 op)
    ?@  ar  boom
    ?^  -.ar  boom
    =/  a  loop(f +.ar)
    ?~  r.a  a
    =/  g  loop(s u.r.a, f [0 -.ar], u u.a)
    ?~  r.g  g
    loop(s u.r.a, f u.r.g, u u.g)
  ?:  =(10 op)
    ?@  ar  boom
    ?@  -.ar  boom
    ?^  -<.ar  boom
    =/  ax=@  -<.ar
    ?:  =(0 ax)  boom
    =/  a  loop(f ->.ar)
    ?~  r.a  a
    =/  b  loop(f +.ar, u u.a)
    ?~  r.b  b
    =/  new=*  u.r.a
    =/  tgt=*  u.r.b
    =/  e
      |-  ^-  (unit *)
      ?:  =(1 ax)  `new
      ?@  tgt  ~
      ?:  =(2 (cap ax))
        =/  h  $(ax (mas ax), tgt -.tgt)
        ?~  h  ~
        `[u.h +.tgt]
      =/  t  $(ax (mas ax), tgt +.tgt)
      ?~  t  ~
      `[-.tgt u.t]
    ?~  e  boom
    [e u.b]
  ?:  =(11 op)
    ?@  ar  boom
    ?@  -.ar  loop(f +.ar)
    =/  a  loop(f ->.ar)
    ?~  r.a  a
    loop(f +.ar, u u.a)
  boom
::
=/  bad=@ud  0
|-  ^-  @
?~  cases  ~&([%xdone bad] bad)
~&  [%xcase nam.i.cases]
=.  nary.cache.state  *(map bell straight)
=.  mono.cache.state  *(map bell straight)
=.  sure.cache.state  *(map bell need-ordered)
=.  inl.cache.state  *(map bell nomm)
=/  old  code.long-ska.state
=/  fol=*  [8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
=/  keys=(list bell)
  %+  murn  ~(tap by code.long-ska.state)
  |=([k=bell v=*] ?:((~(has by old) k) ~ `k))
|-  ^-  @
?~  keys  ^$(cases t.cases)
=/  b=bell  i.keys
?.  ?=(^ less.b)  $(keys t.keys)
=^  pn=prod  ..poke  (poke [%dire b |])
=^  pm=prod  ..poke  (poke [%dire b &])
?>  ?=(%ir -.pn)
?>  ?=(%ir -.pm)
=/  cn=straight-out  p.pn
=/  cm=straight-out  p.pm
=/  nh=@ud  (holes cape.less.b)
=/  tot=@ud  ?:(=(0 nh) 1 (min np 48))
~&  [%xb nam.i.cases `@ux`(mug b) n-args.cn nh]
=/  idx=@ud  0
=|  [runs=@ud skip=@ud nosp=@ud dn=@ud dm=@ud ok=@ud]
|-  ^-  @
?:  =(idx tot)
  ~&  [%xt nam.i.cases `@ux`(mug b) runs skip nosp dn dm ok]
  ^$(keys t.keys, bad (add bad (add dn dm)))
=/  s=*  (fill cape.less.b data.less.b idx (gth nh 1))
=/  ref  (fnock s fol.b 6.000)
?:  &(?=(~ r.ref) =(0 u.ref))  $(idx +(idx), skip +(skip))
=/  a=toon  (mook (mink [s fol.b] ~))
=?  ok  ?=(%0 -.a)  +(ok)
::  the whole-subject form
=^  tm=tone  ..^poke
  (eval-blob [[[`@uvre`0 `s] ~ ~] ~] (~(got by blocks.cm) 0w0) cm ~ ~)
=^  am=toon  ..^poke  (eval-mook tm)
=?  dm  !=(a am)
  ~&  [%xdiff %mono nam.i.cases `@ux`(mug b) idx]
  ~&  [%xdetail sam=?@(s s ?@(+.s +.s +<.s)) mock=?:(?=(%2 -.a) [%2 (scag 1 p.a)] a) ska=?:(?=(%2 -.am) [%2 (scag 1 p.am)] am)]
  +(dm)
::  the n-ary form, where the subject splits
=/  args=(unit (list *))  (split need.cn s)
?~  args  $(idx +(idx), runs +(runs), nosp +(nosp))
?.  =(n-args.cn (lent u.args))
  ~&  [%xargs nam.i.cases `@ux`(mug b) n-args.cn (lent u.args)]
  $(idx +(idx), runs +(runs), dn +(dn))
=/  regs=(map @uvre (unit *))
  =|  out=(map @uvre (unit *))
  =/  r=@uvre  `@`0
  =/  v=(list *)  u.args
  |-  ^-  (map @uvre (unit *))
  ?~  v  out
  $(out (~(put by out) r `i.v), v t.v, r +(r))
=^  tn=tone  ..^poke
  (eval-blob [regs ~] (~(got by blocks.cn) 0w0) cn ~ ~)
=^  an=toon  ..^poke  (eval-mook tn)
=?  dn  !=(a an)
  ~&  [%xdiff %nary nam.i.cases `@ux`(mug b) idx]
  ~&  [%xdetail sam=?@(s s ?@(+.s +.s +<.s)) mock=?:(?=(%2 -.a) [%2 (scag 1 p.a)] a) ska=?:(?=(%2 -.an) [%2 (scag 1 p.an)] an)]
  +(dn)
$(idx +(idx), runs +(runs))
