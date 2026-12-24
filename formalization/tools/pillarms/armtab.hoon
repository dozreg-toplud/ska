::  armtab.hoon (track T, README Gaps 32): the arm table of the library's
::  core, read from its TYPE as the pill holds it: run by runpill.sh, whose
::  subject gives `typ`, the type `p.gun` that the pill's trap keeps (the
::  library's +need is a mold: not used here).  The walk:
::
::    the spine: the payload of the subject, through %cell (a =/ pushes a
::    cell) and %core, each %core a spine core `s<i>` at its axis;
::
::    each core: every arm of its battery (the chapters of the coil), with
::    its axis in the battery (+loot) and in the core (+peg 2), and the type
::    of its product (+play of the limb, %holds opened with +repo, at most
::    20 deep); a product that is a core is told apart by its payload:
::    the payload is the arm's subject (%core, %trap if its battery is the
::    one arm $), or a cell of a sample and that subject (%door, %gate), or
::    anything else (%cory, e.g. a core under a =/);
::
::    descent: into every product that is a core, to depth 4 from a spine
::    core of the library and 1 from one of hoon.hoon (the cores from the
::    one with +ride down), each battery once (by mug of its chapters);
::
::    inner cores: the cores that an arm's body builds and does not return
::    (a |% under =<, |^, |-, a |= passed to a gate, ...), found by a raw
::    walk of the arm's hoon (the battery map of the type) for the core
::    runes, in the order the Nock runs them (=< walks its subject first);
::    each is `<arm>/^k`, k its rank in that order, its battery map the one
::    +open builds, its arms `<arm>/^k/<name>` at their +loot axes, and its
::    arms are walked in turn.  A core rune that builds the arm's product
::    (its map is the product type's) is the product core, not inner.
::
::  Rows, one ~& cord each, tab-separated, between 'armtab-begin' and
::  'armtab-end' (the harness evaluates twice: tools/pillarms/armtab.py keeps
::  the first block):
::
::    C  path  abs  kind  hoon   a core: abs its axis in the core (- if it
::                               is built at run time), hoon y for hoon.hoon
::    A  path  bax  cax  abs  kind   an arm: bax its axis in the battery,
::                               cax in the core, abs in the subject or -
::
::  An inner core has abs -, kind its rune (brcn, brts, brhp, ...); its arms
::  have abs - and kind `inner`.
::
=/  top=type  typ
=/  hty=type  -:!>(*hoon)
|^
~&  'armtab-begin'
=/  r  (spine top 1 0 | ~)
~&  'armtab-end'
-.r
::
++  dec-a  |=(n=@ (a-co:co n))
++  pax-t
  |=  pax=(list term)
  ^-  tape
  =/  out=tape  ~
  =/  fir=?  &
  |-  ^-  tape
  ?~  pax  out
  =/  nam=tape  ?:(=(%$ i.pax) "$" (trip i.pax))
  $(pax t.pax, fir |, out ?:(fir nam :(weld out "/" nam)))
++  unh
  |=  t=type
  =|  k=@ud
  |-  ^-  type
  ?:  (gth k 20)  t
  ?+  t  t
    [%hold *]  $(t ~(repo ut t), k +(k))
    [%face *]  $(t q.t)
    [%hint *]  $(t q.t)
  ==
::  the spine of the subject
::
++  spine
  |=  [t=type ax=@ i=@ud hon=? vis=(set @)]
  ^-  [@ud (set @)]
  =.  t  (unh t)
  ?+  t  [0 vis]
    [%cell *]  $(t q.t, ax (peg ax 3))
    [%core *]
    =?  hon  ?=(^ (loot %ride q.r.q.t))  &
    =/  nam=term  (crip "s{(dec-a i)}")
    =^  n  vis  (core t `ax ~[nam] ?:(hon 1 4) hon %spine vis)
    =^  m  vis  $(t p.t, ax (peg ax 3), i +(i))
    [(add n m) vis]
  ==
::  the arms of a core, and the cores they build
::
++  arm-names
  |=  dom=(map term (map term hoon))
  ^-  (list term)
  =|  out=(list term)
  |-  ^-  (list term)
  ?~  dom  out
  =.  out  (names-in q.n.dom out)
  =.  out  $(dom l.dom)
  $(dom r.dom)
::  (no +turn, +sort or +zing over these: wet gates on them fail with
::  fuse-loop, as tools/hoon/README.md says of shapecoldump.hoon)
++  names-in
  |=  [w=(map term hoon) out=(list term)]
  ^-  (list term)
  ?~  w  out
  =.  out  [p.n.w out]
  =.  out  $(w l.w)
  $(w r.w)
++  core
  |=  [t=type ab=(unit @) pax=(list term) lim=@ud hon=? kic=@tas vis=(set @)]
  ^-  [@ud (set @)]
  ?>  ?=([%core *] t)
  =/  dom  q.r.q.t
  ?:  (~(has in vis) (mug dom))  [0 vis]
  =.  vis  (~(put in vis) (mug dom))
  ~&  %-  crip
      ;:  weld  "C\09"  (pax-t pax)  "\09"  ?~(ab "-" (dec-a u.ab))  "\09"
        (trip kic)  "\09"  ?:(hon "y" "n")
      ==
  =/  nams  (arm-names dom)
  =/  cnt=@ud  0
  |-  ^-  [@ud (set @)]
  ?~  nams  [cnt vis]
  =/  nam  i.nams
  =/  lot  (loot nam dom)
  ?>  ?=(^ lot)
  =/  bax=@  p.u.lot
  =/  cax=@  (peg 2 bax)
  =/  abs=(unit @)  ?~(ab ~ `(peg u.ab cax))
  =/  hol=type  (~(play ut t) [%limb nam])
  =/  sub=type  ?:(?=([%hold *] hol) p.hol %void)
  =/  pro=type  (unh hol)
  =/  kin=@tas
    ?.  ?=([%core *] pro)  %value
    =/  one=?  =(~[%$] (arm-names q.r.q.pro))
    ?:  =(p.pro sub)  ?:(one %trap %core)
    =/  pay=type  p.pro
    ?.  ?=([%cell *] pay)  %cory
    ?.  =(q.pay sub)  %cory
    ?:(one %gate %door)
  =/  pat  (weld pax ~[nam])
  ~&  %-  crip
      ;:  weld  "A\09"  (pax-t pat)  "\09"  (dec-a bax)  "\09"  (dec-a cax)
        "\09"  ?~(abs "-" (dec-a u.abs))  "\09"  (trip kin)
      ==
  =/  inn=@ud
    tot:(inner q.u.lot pat [0 ?.(?=([%core *] pro) ~ `q.r.q.pro) 0])
  =^  n  vis
    ?.  &(?=([%core *] pro) (gth lim 0))  [0 vis]
    (core pro ~ pat (dec lim) hon kin vis)
  $(nams t.nams, cnt (add +(cnt) (add inn n)))
::  the core runes
++  ctag
  |=  a=*
  ?=(?(%brbc %brcb %brcl %brcn %brdt %brkt %brhp %brsg %brtr %brts %brpt %brwt) a)
::  the battery map of a core rune, as +open builds it
++  cdom
  |=  gen=hoon
  =|  n=@ud
  |-  ^-  (unit (map term tome))
  ?:  (gth n 12)  ~
  ?+  gen  ?.((ctag -.gen) ~ $(gen ~(open ap gen), n +(n)))
    [%brcn *]  `q.gen
    [%brpt *]  `q.gen
    [%tsls *]  $(gen q.gen, n +(n))
    [%tsgl *]  $(gen q.gen, n +(n))
    [%ktbr *]  $(gen p.gen, n +(n))
    [%ktwt *]  $(gen p.gen, n +(n))
  ==
::  the core that the hoon `gen` returns, if a core rune builds it at its
::  top (under %dbug, casts and hints): its rune and battery map
++  pdom-of
  |=  gen=hoon
  =|  n=@ud
  |-  ^-  (unit [@tas (map term tome)])
  ?:  (gth n 30)  ~
  ?+    gen
      ?^  -.gen  ~
      ?.  &((ctag -.gen) !?=(?(%brkt %brhp) -.gen))  ~
      =/  tag=@tas  -.gen
      (bind (cdom gen) |=(d=(map term tome) [tag d]))
    [%dbug *]  $(gen q.gen, n +(n))
    [%note *]  $(gen q.gen, n +(n))
    [%kthp *]  $(gen q.gen, n +(n))
    [%ktls *]  $(gen q.gen, n +(n))
    [%sgfs *]  $(gen q.gen, n +(n))
    [%sggr *]  $(gen q.gen, n +(n))
    [%sgbr *]  $(gen q.gen, n +(n))
    [%sgcb *]  $(gen q.gen, n +(n))
    [%sgcn *]  $(gen s.gen, n +(n))
    [%sggl *]  $(gen q.gen, n +(n))
    [%sgbc *]  $(gen q.gen, n +(n))
    [%sgls *]  $(gen q.gen, n +(n))
    [%sgpm *]  $(gen r.gen, n +(n))
    [%sgts *]  $(gen q.gen, n +(n))
    [%sgwt *]  $(gen s.gen, n +(n))
    [%sgzp *]  $(gen q.gen, n +(n))
  ==
::  the arms of an inner core at `pat` with battery map `dom`, printed with
::  what they build: an arm whose hoon returns a core (pdom-of) is that core,
::  `<arm>` with arms `<arm>/<name>`; else its inner cores are `<arm>/^k`
++  arms-of
  |=  [pat=(list term) dom=(map term tome)]
  ^-  @ud
  =/  nams  (arm-names dom)
  =/  tot=@ud  0
  |-  ^-  @ud
  ?~  nams  tot
  =/  lot  (loot i.nams dom)
  ?>  ?=(^ lot)
  =/  apat  (weld pat ~[i.nams])
  =/  pd  (pdom-of q.u.lot)
  ~&  %-  crip
      ;:  weld  "A\09"  (pax-t apat)  "\09"  (dec-a p.u.lot)  "\09"
        (dec-a (peg 2 p.u.lot))  "\09-\09"  ?~(pd "inner" "core")
      ==
  =/  m=@ud
    ?~  pd  tot:(inner q.u.lot apat [0 ~ 0])
    ~&  %-  crip
        ;:  weld  "C\09"  (pax-t apat)  "\09-\09"  (trip -.u.pd)  "\09n"
        ==
    +((arms-of apat +.u.pd))
  $(nams t.nams, tot (add tot m))
::  the inner cores of the hoon `gen` of the arm at `pax`, printed; tot
::  counts them, pdom is the product's map until it is met, k the next rank
++  inner
  |=  [gen=* pax=(list term) st=[tot=@ud pdom=(unit (map term tome)) k=@ud]]
  ^+  st
  ?@  gen  st
  ?:  &(?=(@ -.gen) (ctag -.gen))
    =/  dom  (cdom !<(hoon [hty gen]))
    ?~  dom  st
    ?:  =(pdom.st dom)  st(pdom ~)
    =/  pat  (weld pax ~[(crip "^{(dec-a k.st)}")])
    ~&  %-  crip
        ;:  weld  "C\09"  (pax-t pat)  "\09-\09"  (trip -.gen)  "\09n"
        ==
    st(tot (add +(tot.st) (arms-of pat u.dom)), k +(k.st))
  ?:  ?=([%tsgl * *] gen)
    $(gen +<.gen, st $(gen +>.gen))
  $(gen +.gen, st $(gen -.gen))
--
