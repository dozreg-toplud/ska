::  o44search.hoon (track O44, 2026-12-07, TEST ONLY): can +fork emit a
::  straight on which +optimize keeps a reachable block that reads an
::  undefined register (O43's witMeetTwin shape)?  (CALLS &, track O48: the
::  grammar also makes calls [2 a [1 b]] of a known formula.)  A random search by
::  execution on the REAL compiler: per formula (random over a grammar, see
::  +gen below; the subject unknown, a whole-subject compile as
::  aliascheck.hoon makes it: +ska-poke, +scc-of, +compiled-mono), the raw
::  straight, then +optimize under +mule.  Counted: rb, the raw straight has a
::  REACHABLE block that reads a register no parameter, no op and no argument
::  defines; cr, +optimize crashes (+alias reads every jump argument with
::  +got:by); ob, +optimize's output has such a reachable block.  Printed:
::  [%o44 %found ..] for cr / ob (none so far), [%o44 %rb fol n-bad n-args
::  blocks] for the first 400 rb straights (blocks in Polish notation as
::  rawinvdump.hoon prints them, %imm payloads mugged: o44search.py --lean
::  makes them Lean data for the model's level / alias checks), and the
::  totals [%o44 %total n cell err rb cr ob].  SEED, NNN, DEPTH, TWIN are
::  filled by o44search.sh (TWIN & biases the grammar to re-tests of two
::  subject slots and %6 with equal branches).  The blocks are walked as raw
::  nouns: the library's types do not fuse with the test's own (fuse-loop).
=*  mb  ,[par=(list @) body=(list *) fin=*]
=/  jr
  |=  j=*
  ^-  [(list @) @]
  =/  jj  ;;([args=(list (unit @)) there=@] j)
  [(murn args.jj same) there.jj]
::  [reads def] of an op
=/  rd-op
  |=  p=*
  ^-  [(list @) (unit @)]
  =/  t=@  ;;(@ -.p)
  ?:  =(t %imm)  [~ `;;(@ +>.p)]
  ?:  ?=(?(%mov %inc %hed %tal) t)  [~[;;(@ +<.p)] `;;(@ +>.p)]
  ?:  =(t %con)  [~[;;(@ +<.p) ;;(@ +>-.p)] `;;(@ +>+.p)]
  ?:  ?=(?(%cel %lob) t)  [~[;;(@ +.p)] ~]
  ?:  =(t %equ)  [~[;;(@ +<.p) ;;(@ +>.p)] ~]
  ?:  ?=(?(%hsp %hse %hcp %hce) t)  [~ ~]
  ?:  ?=(?(%hdp %hde) t)  [~[;;(@ +>-.p)] ~]
  ?:  ?=(?(%hmp %hme) t)  [;;((list @) +>-.p) ~]
  ?:  ?=(?(%spy %nok) t)  [~[;;(@ +<.p) ;;(@ +>-.p)] `;;(@ +>+.p)]
  ?:  =(t %cal)  [;;((list @) +>-.p) `;;(@ +>+.p)]
  ?:  ?=(?(%caf %cam) t)  [;;((list @) +>-.p) `;;(@ +>+<.p)]
  ?:  =(t %csl)  [~[;;(@ +>-.p)] `;;(@ +>+.p)]
  ?:  ?=(?(%csf %csm) t)  [~[;;(@ +>-.p)] `;;(@ +>+<.p)]
  ~|  [%o44-op t]  !!
::  [reads targets] of an end
=/  rd-fin
  |=  f=*
  ^-  [(list @) (list @)]
  =/  t=@  ;;(@ -.f)
  ?:  ?=(?(%clq %brn %brz) t)
    =/  z  (jr +>-.f)
    =/  o  (jr +>+.f)
    [[;;(@ +<.f) (weld -.z -.o)] ~[+.z +.o]]
  ?:  =(t %eqq)
    =/  z  (jr +>+<.f)
    =/  o  (jr +>+>.f)
    [[;;(@ +<.f) ;;(@ +>-.f) (weld -.z -.o)] ~[+.z +.o]]
  ?:  =(t %lti)
    =/  z  (jr +>+<.f)
    =/  o  (jr +>+>.f)
    [[;;(@ +>-.f) (weld -.z -.o)] ~[+.z +.o]]
  ?:  =(t %hop)
    =/  z  (jr +.f)
    [-.z ~[+.z]]
  ?:  ?=(?(%jmp %jmf) t)  [;;((list @) +>-.f) ~]
  ?:  ?=(?(%jsp %jsf) t)  [~[;;(@ +>-.f)] ~]
  ?:  =(t %don)  [~[;;(@ +.f)] ~]
  ?:  =(t %bom)  [~ ~]
  ~|  [%o44-fin t]  !!
::  the map as a list of [label blob], walked as a raw tree
=/  kvs
  |=  m=*
  ^-  (list [@ *])
  =|  acc=(list [@ *])
  |-  ^-  (list [@ *])
  ?@  m  acc
  =/  kv=*  -.m
  =.  acc  [[;;(@ -.kv) +.kv] acc]
  =.  acc  $(m +<.m)
  $(m +>.m)
::  the reachable blocks of 0w0 that read a register no parameter, no op and
::  no argument defines
=/  getb
  |=  [ls=(list [@ *]) k=@]
  ^-  [? *]
  |-  ^-  [? *]
  ?~  ls  [| 0]
  ?:  =(k -.i.ls)  [& +.i.ls]
  $(ls t.ls)
=/  defs
  |=  body=(list *)
  ^-  (list @)
  =|  out=(list @)
  |-  ^-  (list @)
  ?~  body  out
  =/  d  +:(rd-op i.body)
  ?:  =(~ d)  $(body t.body)
  $(body t.body, out [;;(@ +.d) out])
=/  uses
  |=  body=(list *)
  ^-  (list @)
  =|  out=(list @)
  |-  ^-  (list @)
  ?~  body  out
  $(body t.body, out (weld -:(rd-op i.body) out))
=/  badof
  |=  [n=@ud bl0=*]
  ^-  (list @)
  =/  ls=(list [@ *])  (kvs bl0)
  =|  df=(set @)
  =.  df
    =/  l  ls
    |-  ^-  (set @)
    ?~  l  df
    =/  b  ;;(mb +.i.l)
    =.  df  (~(gas in df) par.b)
    =.  df  (~(gas in df) (defs body.b))
    $(l t.l)
  =|  seen=(set @)
  =/  todo=(list @)  ~[0]
  =|  bad=(list @)
  |-  ^-  (list @)
  ?~  todo  (flop bad)
  ?:  (~(has in seen) i.todo)  $(todo t.todo)
  =.  seen  (~(put in seen) i.todo)
  =/  g  (getb ls i.todo)
  ?.  -.g  $(todo t.todo)
  =/  b  ;;(mb +.g)
  =/  f  (rd-fin fin.b)
  =/  rs=(list @)  (weld -.f (uses body.b))
  =/  isbad=?
    |-  ^-  ?
    ?~  rs  |
    ?:  |((lth i.rs n) (~(has in df) i.rs))  $(rs t.rs)
    &
  =?  bad  isbad  [i.todo bad]
  $(todo (weld +.f t.todo))
=/  check
  |=  fol=*
  ^-  [rb=(list @) cr=? ob=(list @) raw=straight]
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
  =^  scc=(set bell)  sccs.cache.state
    (scc-of func calls.long-ska.state sccs.cache.state)
  =^  raw=straight  cache.state  (compiled-mono func scc)
  =/  rb  (badof n-args.raw `*`blocks.raw)
  =/  o  (mule |.(`*`(optimize raw)))
  ?.  =(%& -.o)  [rb & ~ raw]
  =/  out=*  +.o
  [rb | (badof ;;(@ +<.out) +>.out) raw]
=/  seed=@  SEED
=/  total=@ud  NNN
=/  depth=@ud  DEPTH
=/  twin=?  TWIN
=/  calls=?  CALLS
=/  leaves=(list *)  ~[[1 0] [1 1] [0 1] [0 2] [0 3] [0 6] [0 7] [0 14] [0 15] [0 0] [1 0] [1 1]]
=/  conds=(list *)
  ?:  twin  ~[[0 2] [0 6] [0 2] [0 6] [0 2] [0 6] [0 14] [3 [0 7]]]
  ~[[0 2] [0 6] [0 14] [0 2] [0 6] [5 [0 2] [0 6]] [3 [0 7]] [3 [0 3]] [5 [0 6] [1 0]]]
=/  pol
  |=  n=*
  ^-  tape
  ?@  n  (a-co:co n)
  :(weld "c." $(n -.n) "." $(n +.n))
::  the raw blocks as rawinvdump.hoon prints them: [label blob] list, %imm
::  payloads replaced by their mugs
=/  mugged
  |=  bl0=*
  ^-  *
  =/  ls=(list [@ *])  (kvs bl0)
  =|  out=(list *)
  |-  ^-  *
  ?~  ls  out
  =/  b  ;;(mb +.i.ls)
  =/  bo=(list *)
    =/  l  body.b
    =|  acc=(list *)
    |-  ^-  (list *)
    ?~  l  (flop acc)
    =/  p=*  i.l
    =?  p  &(?=(^ p) =(%imm -.p))  [%imm (mug +<.p) +>.p]
    $(l t.l, acc [p acc])
  $(ls t.ls, out [[-.i.ls par.b bo fin.b] out])
=/  rng  ~(. og seed)
=/  gen
  |=  [d=@ud r=_rng]
  ^-  [* _rng]
  =^  k  r  (rads:r ?:(calls 13 12))
  ?:  |(=(0 d) (lth k 3))
    =^  i  r  (rads:r (lent leaves))
    [(snag i leaves) r]
  ?:  =(k 3)
    =^  a  r  $(d (dec d))
    =^  b  r  $(d (dec d))
    [[a b] r]
  ?:  (lth k 9)
    =^  j  r  (rads:r 4)
    =^  c  r
      ?:  =(0 j)  $(d (dec d))
      =^  i  r  (rads:r (lent conds))
      [(snag i conds) r]
    =^  a  r  $(d (dec d))
    =^  tw  r  (rads:r 3)
    ?:  &(twin =(0 tw))  [[6 c a a] r]
    =^  b  r  $(d (dec d))
    [[6 c a b] r]
  ?:  =(k 9)
    =^  a  r  $(d (dec d))
    =^  b  r  $(d (dec d))
    [[7 a b] r]
  ?:  =(k 10)
    =^  a  r  $(d (dec d))
    =^  b  r  $(d (dec d))
    [[8 a b] r]
  ?:  =(k 12)
    ::  CALLS & (track O48): a call of a known formula on a computed subject
    =^  a  r  $(d (dec d))
    =^  b  r  $(d (dec d))
    [[2 a [1 b]] r]
  =^  a  r  $(d (dec d))
  [[4 a] r]
=|  cnt=[n=@ud cell=@ud err=@ud rb=@ud cr=@ud ob=@ud]
=|  shown=@ud
|-  ^-  @
?:  =(n.cnt total)
  ~&  [%o44 %total cnt]
  0
=^  fol  rng  (gen depth rng)
=.  n.cnt  +(n.cnt)
?@  fol  $
=.  cell.cnt  +(cell.cnt)
=/  m  (mule |.((check fol)))
?.  =(%& -.m)
  =.  err.cnt  +(err.cnt)
  $
=/  r  ;;([rb=(list @) cr=? ob=(list @) raw=*] +.m)
=?  rb.cnt  ?=(^ rb.r)  +(rb.cnt)
=?  cr.cnt  cr.r  +(cr.cnt)
=?  ob.cnt  ?=(^ ob.r)  +(ob.cnt)
~?  |(cr.r ?=(^ ob.r))  [%o44 %found (crip (pol fol)) (lent rb.r) cr.r (lent ob.r)]
?.  &(?=(^ rb.r) (lth shown 400))  $
=.  shown  +(shown)
=/  raw  ;;([need=* n-args=@ blocks=*] raw.r)
~&  [%o44 %rb (crip (pol fol)) (lent rb.r) n-args.raw (crip (pol (mugged blocks.raw)))]
$
