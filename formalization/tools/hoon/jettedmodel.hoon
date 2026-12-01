::  jettedmodel.hoon (track P17, 2026-12-01): the gate `jetted` of +ska-poke
::  (lines 1863 to 1868) against the model jetP of lemmas/Glue/Instance17.lean,
::  over the pokes of hotempty.hoon (the pokes Reach admits; call.cole is not
::  empty from the eighth poke on).  Before every %full, from the state before
::  it, the driver reruns the analysis half of +ska-poke as the arm does
::  (regs, dats, memo, dat, jetted) and, on every bell of
::  B = keys of dats + keys of code.lon + the %2 info bells of the nomms of
::  dats and of code.lon, compares
::    gate   (jetted c)
::    model  c is a key of call.cole of the OLD jets, or +cole-match of c at
::           its seek (& with no datum) on core.regs, arms.regs, hot is a cell
::  (the model is written apart; a crash of either stops the test).  Printed
::  per %full: %nb the bells, %diff where they differ, %jet where the gate
::  says yes, %has by call.cole, %cm by +cole-match, %untidy the bells of B
::  whose less is not Tidy (lemmas/Ska/PassMeasureK.lean), %nodat those with
::  no datum, %tem / %temu the templates of core.regs and those that are not
::  tidy cells, %newk / %newu the keys of baked that code.lon lacks and the
::  untidy ones, %cole the size of call.cole before the poke, %rels / %relu
::  the elements of the sets of root.regs and batt.regs and those that are
::  not a non-empty list of atoms (the clause of RegsOK added by P17).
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
=/  infos
  |=  n=*
  ^-  (list *)
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2     =/  inf=*  +>+.n
           =/  rest=(list *)  (weld $(n +<.n) $(n +>-.n))
           ?@  inf  rest
           [+<.inf rest]
    %3     $(n +<.n)
    %4     $(n +<.n)
    %5     (weld $(n +<.n) $(n +>.n))
    %6     :(weld $(n +<.n) $(n +>-.n) $(n +>+.n))
    %7     (weld $(n +<.n) $(n +>.n))
    %10    (weld $(n +<+.n) $(n +>.n))
    %11    ?@  +<.n  $(n +>.n)
           (weld $(n +<+.n) $(n +>.n))
    %12    (weld $(n +<.n) $(n +>.n))
    %mean  (weld $(n +<.n) $(n +>.n))
  ==
=/  tmm=sock  [& [[ma mb] [1 2 3 4 5 6 0]]]
=/  tmc=sock  [& [[mc mb] [1 2 3 4 5 6 0]]]
=/  cand=(set ring)  (silt `(list ring)`~[[/mm 4] [/mm 5] [/mc 4] [/mc 5]])
=/  cmds=(list $%([%f s=* f=*] [%d k=@ m=?] [%a r=? p=(list [path sock])] [%j k=@]))
  :~  [%j 0]
      [%f 0 fk]
      [%j 0]
      [%f 0 [4 0 1]]
      [%f 0 fc]
      [%f [0 [fid [fw fm2]]] [0 0]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a | ~[[/mm tmm]]]
      [%j 0]
      [%j 0]
      [%f 7 dec]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%d 0 &]
      [%d 1 |]
      [%f 0 fc]
      [%j 0]
      [%f [0 [fid [fw fm2]]] fid]
      [%f [even [5 0]] [9 2 0 1]]
      [%a & ~[[/mm tmm]]]
      [%d 2 &]
      [%j 0]
      [%f [[ma mb] [9 8 7 0]] [9 5 [0 1]]]
      [%f [[ma mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%f 9 [6 [5 [0 1] 1 0] [1 0] 0 0]]
      [%j 0]
      [%d 3 |]
      [%f 3 [11 1.886.217.588 [1 0]]]
      [%a | ~[[/mc tmc]]]
      [%d 5 &]
      [%j 0]
      [%f [0 [fw fm2]] [2 [0 1] 0 2]]
      [%d 4 &]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%a & ~]
      [%a | ~[[/mm tmm]]]
      [%d 6 |]
      [%j 0]
      [%j 0]
      [%f 0 fc]
      [%a | ~[[/mc tmc]]]
      [%f [[mc mb] [1 2 3 4 5 6 0]] [9 4 [0 1]]]
      [%j 0]
  ==
=/  tidy
  |=  s=sock
  ^-  ?
  ?@  s  &
  =/  c=*  cape.s
  =/  d=*  data.s
  |-  ^-  ?
  ?:  =(| c)  =(0 d)
  ?:  =(& c)  &
  ?@  c  |
  ?@  d  |
  ?&  !&(=(| -.c) =(| +.c))
      $(c -.c, d -.d)
      $(c +.c, d +.d)
  ==
=|  n=@ud
|-
?~  cmds  0
=/  c  i.cmds
=/  lon=long-ska  long-ska.state
=/  hot=(set ring)  ~(key by jets-hot.state)
=/  ovo=*
  ?-    -.c
      %f  [%full s.c ;;(^ f.c)]
      %a  [%fast r.c p.c]
      %d
    =/  ks=(list bell)  ~(tap in ~(key by code.long-ska.state))
    [%dire (snag (mod k.c (lent ks)) ks) m.c]
  ::
      %j  [%jets ~]
  ==
=/  res=*
  ?.  ?=(%f -.c)  ~
  =/  old=long-ska  lon
  =/  fol=^  ;;(^ f.c)
  =/  root-identity=identity  [[& s.c] fol]
  =/  [g=callgraph =regs]
    (ska-callgraph root-identity memo.lon [root core batt arms ~]:jets.lon)
  =/  pruned=callgraph  (prune-callgraph g root-identity)
  =/  root-datum=datum  (~(got by pruned) root-identity)
  =/  [dats=(map bell datum) memo=_memo.lon]
    %-  ~(rep by pruned)
    |=  [[id=identity d=datum] dats=(map bell datum) =_memo.lon]
    :-  (~(put by dats) [less-code.d fol.id] d)
    =/  entry  (memo-final-entry id d)
    (put:mi memo -.entry +.entry)
  =.  memo.lon  memo
  =/  dat
    |=  b=bell
    ^-  (unit datum)
    ?^  d=(~(get by dats) b)  d
    ?^  m=(~(get by (gut:mi memo.lon fol.b)) less.b)  `+.u.m
    ~
  =/  root-bell=bell  [less-code.root-datum fol]
  =/  jetted
    |=  c=bell
    ^-  ?
    ?|  (~(has by call.cole.jets.lon) c)
        ?=(^ (cole-match c ?~(d=(dat c) & seek.u.d) core.regs arms.regs hot))
    ==
  =/  [baked=(map bell [=nomm calls=(set bell) seek=cape]) vars=(jug bell bell)]
    (bake-graph root-bell dat jetted vars.lon)
  =/  bs=(set *)
    =/  a=(set *)  (silt (turn ~(tap in ~(key by dats)) |=(b=bell `*`b)))
    =.  a  (~(gas in a) (turn ~(tap in ~(key by code.old)) |=(b=bell `*`b)))
    =.  a
      %+  roll  ~(val by dats)
      |=  [d=datum a=_a]
      (~(gas in a) (infos `*`nomm.d))
    %+  roll  ~(val by code.old)
    |=  [e=code-entry a=_a]
    (~(gas in a) (infos `*`nomm.e))
  =/  bl=(list bell)  (turn ~(tap in bs) |=(x=* ;;(bell x)))
  =/  has-m  |=(c=bell ?=(^ (~(get by call.cole.jets.old) c)))
  =/  cm-m
    |=  c=bell
    =/  d=(unit datum)  (dat c)
    =/  sek=cape  ?~(d & seek.u.d)
    ?=(^ (cole-match c sek core.regs arms.regs hot))
  =/  model  |=(c=bell |((has-m c) (cm-m c)))
  =/  tems=(list sock)
    (zing (turn ~(val by core.regs) |=(s=(set sock) ~(tap in s))))
  =/  is-lest
    |=  p=*
    ^-  ?
    ?@  p  |
    =/  h=*  -.p
    =/  t=*  +.p
    ?^  h  |
    |-  ^-  ?
    ?@  t  =(0 t)
    =/  h2=*  -.t
    ?^  h2  |
    $(t +.t)
  =/  vals
    |=  m=*
    ^-  (list *)
    ?@  m  ~
    =/  n=*  -.m
    =/  lr=*  +.m
    ?@  n  ~
    ?@  lr  ~
    [+.n (weld $(m -.lr) $(m +.lr))]
  =/  elems
    |=  s=*
    ^-  (list *)
    ?@  s  ~
    =/  lr=*  +.s
    ?@  lr  ~
    [-.s (weld $(s -.lr) $(s +.lr))]
  =/  rels=(list *)
    (zing (turn (weld (vals `*`root.regs) (vals `*`batt.regs)) elems))
  =/  newk=(list bell)
    (skip ~(tap in ~(key by baked)) |=(b=bell (~(has by code.old) b)))
  :*  %nb  (lent bl)
      %diff  (lent (skip bl |=(c=bell =((jetted c) (model c)))))
      %jet  (lent (skim bl jetted))
      %has  (lent (skim bl has-m))
      %cm  (lent (skim bl cm-m))
      %untidy  (lent (skip bl |=(c=bell (tidy less.c))))
      %nodat  (lent (skim bl |=(c=bell ?=(~ (dat c)))))
      %tem  (lent tems)
      %temu  (lent (skip tems |=(s=sock &(?=(^ s) (tidy s)))))
      %newk  (lent newk)
      %newu  (lent (skip newk |=(b=bell (tidy less.b))))
      %cole  ~(wyt by call.cole.jets.old)
      %rels  (lent rels)
      %relu  (lent (skip rels is-lest))
  ==
~?  ?=(%f -.c)  [%j n res]
=^  p  ..poke  (poke ovo)
$(cmds t.cmds, n +(n))
