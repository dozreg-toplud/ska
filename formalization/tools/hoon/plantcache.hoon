::  plantcache.hoon (track P12, 2026-12-01): TRUTH of the poke leaves that
::  were asked at EVERY `PGood` / `PGood6` state (`UnaryKeeps`,
::  `UnaryCacheKeeps6`, `UnarySccsIs6`, `UnaryRestKeys6`, `DireLeaves.naryCls`,
::  `naryKeys`; lemmas/Glue/PokeDireReach.lean).  At a state reached by nine
::  %full pokes, for every key `b` of the code table, after +scc-of, the
::  cache is replaced by one the invariant `PGood6` allows and the two gates
::  +compile-unary and +compile-scc are rerun at `b` and its SCC:
::    %rot   nary, mono, sure empty; inl.cache holds, at every key of code,
::           the nomm of ANOTHER key (`CacheGood.inlKeys` asks a key of code
::           and a nomm value, not the key's own nomm)
::    %odd   nary, mono, sure empty; inl.cache holds at `b` a nomm the
::           analysis never makes: [%0 0], a %10 at axis 0, an indirect call
::    %sure  the state's cache without the SCC of `b` in nary and sure, every
::           value of sure.cache replaced (the invariant constrains the keys
::           of sure.cache only): an atom, [%this ~], a pair
::    %nary  the same, every nary.cache value replaced by another key's
::           straight (as %doc of unaryenv.hoon; keys kept)
::  Checked where the gate returns: %opt the pill's +optimize returns on the
::  key's straight, on every straight of the map returned and on every NEW
::  straight of nary.cache (the pill half of `OptTotal`); %keys the keys of
::  sure.cache are those of nary.cache, the keys of inl.cache, nary.cache and
::  mono.cache are keys of code; %sccs sccs.cache is unchanged.
::  Counters per plant and gate: [runs returned crashed opt-bad keys-bad
::  sccs-bad differs] (differs: the key's straight is not the one of the
::  state's own cache).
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
=/  mk  |=(n=* !<(comp-cache [-:!>(*comp-cache) n]))
=/  rots
  |=  m=(map bell straight)
  ^-  (map bell straight)
  =/  l=(list [p=bell q=straight])  ~(tap by m)
  ?~  l  m
  =/  vs=(list straight)  (snoc (turn t.l |=([p=bell q=straight] q)) q.i.l)
  =|  o=(map bell straight)
  =/  ks=(list [p=bell q=straight])  l
  |-  ^+  o
  ?~  ks  o
  ?~  vs  o
  $(ks t.ks, vs t.vs, o (~(put by o) p.i.ks i.vs))
=/  rotn
  |=  cod=_code:*long-ska
  ^-  (map bell nomm)
  =/  l=(list [p=bell q=code-entry])  ~(tap by cod)
  ?~  l  ~
  =/  vs=(list nomm)  (snoc (turn t.l |=([p=bell q=code-entry] nomm.q)) nomm.q.i.l)
  =|  o=(map bell nomm)
  =/  ks=(list [p=bell q=code-entry])  l
  |-  ^+  o
  ?~  ks  o
  ?~  vs  o
  $(ks t.ks, vs t.vs, o (~(put by o) p.i.ks i.vs))
=/  optok
  |=  s=straight
  ^-  ?
  =/  r  (mule |.((optimize s)))
  ?=(%& -.r)
=/  judge
  |=  [st=_state ca=comp-cache c=comp-cache ss=(list straight)]
  ^-  [o=? k=? s=?]
  =/  cod  code.long-ska.st
  =/  new=(list straight)
    %+  murn  ~(tap by nary.c)
    |=  [p=bell q=straight]
    ?:  =(`q (~(get by nary.ca) p))  ~
    `q
  :+  (levy (weld ss new) optok)
    ?&  =(~(key by `(map * *)`sure.c) ~(key by `(map * *)`nary.c))
        (levy ~(tap in ~(key by inl.c)) ~(has by cod))
        (levy ~(tap in ~(key by nary.c)) ~(has by cod))
        (levy ~(tap in ~(key by mono.c)) ~(has by cod))
    ==
  =(sccs.c sccs.ca)
=/  plant
  |=  st=_state
  ^-  @
  =/  ent=(list [b=bell e=code-entry])  ~(tap by code.long-ska.st)
  =/  ls  [code jets calls]:long-ska.st
  =/  tally
    |=  [tag=* b=bell scc=(set bell) ref=(unit straight) ca=comp-cache acc=[u=(list @ud) s=(list @ud)]]
    ^-  [u=(list @ud) s=(list @ud)]
    =/  ru  (mule |.((compile-unary b scc ls jets-hot.st ca)))
    =/  rs  (mule |.((compile-scc scc ls jets-hot.st ca)))
    =/  bump
      |=  [l=(list @ud) ok=? j=[o=? k=? s=?] df=?]
      ^-  (list @ud)
      =/  l=(list @ud)  ?~(l ~[0 0 0 0 0 0 0] l)
      :~  +((snag 0 l))
          ?:(ok +((snag 1 l)) (snag 1 l))
          ?:(ok (snag 2 l) +((snag 2 l)))
          ?:(&(ok !o.j) +((snag 3 l)) (snag 3 l))
          ?:(&(ok !k.j) +((snag 4 l)) (snag 4 l))
          ?:(&(ok !s.j) +((snag 5 l)) (snag 5 l))
          ?:(&(ok df) +((snag 6 l)) (snag 6 l))
      ==
    =/  ju=[o=? k=? s=?]
      ?.  ?=(%& -.ru)  [& & &]
      (judge st ca cache.p.ru [-<.p.ru ~(val by ->.p.ru)])
    =/  js=[o=? k=? s=?]
      ?.  ?=(%& -.rs)  [& & &]
      (judge st ca cache.p.rs ~(val by -.p.rs))
    =/  du=?  ?.(?=(%& -.ru) | ?~(ref | !=(u.ref -<.p.ru)))
    ~?  |(!o.ju !k.ju !s.ju !o.js !k.js !s.js)  [%bad tag ju js b]
    [(bump u.acc ?=(%& -.ru) ju du) (bump s.acc ?=(%& -.rs) js |)]
  =|  $:  rot=[u=(list @ud) s=(list @ud)]
          odd=[u=(list @ud) s=(list @ud)]
          sur=[u=(list @ud) s=(list @ud)]
          nar=[u=(list @ud) s=(list @ud)]
      ==
  |-
  ?~  ent
    ~&  [%plant %rot rot]
    ~&  [%plant %odd odd]
    ~&  [%plant %sure sur]
    ~&  [%plant %nary nar]
    0
  =/  b=bell  b.i.ent
  =/  qw  (scc-of b calls.long-ska.st sccs.cache.st)
  =/  scc=(set bell)  -.qw
  =/  ca0=comp-cache  cache.st(sccs +.qw)
  =/  rw  (mule |.((compile-unary b scc ls jets-hot.st ca0)))
  =/  ref=(unit straight)  ?.(?=(%& -.rw) ~ `-<.p.rw)
  =/  cold=comp-cache  ca0(nary ~, mono ~, sure ~, inl ~)
  =/  warm=comp-cache
    %=  ca0
      nary  (~(rep in scc) |=([m=bell a=_nary.ca0] (~(del by a) m)))
      sure  (~(rep in scc) |=([m=bell a=_sure.ca0] (~(del by a) m)))
      mono  ~
    ==
  =.  rot  (tally %rot b scc ref cold(inl (rotn code.long-ska.st)) rot)
  =/  odds=(list nomm)
    :~  [%0 0]
        [%10 [0 [%0 1]] [%0 1]]
        [%2 [%0 1] [%0 1] ~]
    ==
  =.  odd
    |-  ^+  odd
    ?~  odds  odd
    $(odds t.odds, odd (tally [%odd i.odds] b scc ref cold(inl (~(put by *(map bell nomm)) b i.odds)) odd))
  =/  gs=(list *)  ~[7 [%this ~] [[%this ~] [%none ~]]]
  =.  sur
    |-  ^+  sur
    ?~  gs  sur
    =/  sn=*  (~(run by `(map * *)`sure.warm) |=(* i.gs))
    =/  cg=comp-cache  (mk [nary.warm mono.warm sccs.warm inl.warm sn])
    $(gs t.gs, sur (tally [%sure i.gs] b scc ref cg sur))
  =.  nar  (tally %nary b scc ref warm(nary (rots nary.warm)) nar)
  $(ent t.ent)
=|  n=@ud
|-
?~  cmds
  ~&  [%keys ~(wyt by code.long-ska.state) %hot0 =(~ jets-hot.state)]
  (plant state)
=^  p  ..poke  (poke [%full s.i.cmds ;;(^ f.i.cmds)])
$(cmds t.cmds, n +(n))
