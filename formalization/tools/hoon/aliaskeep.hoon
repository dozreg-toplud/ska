::  aliaskeep.hoon (track X9, 2026-12-05, TEST ONLY): which blocks the REAL
::  +alias keeps on every raw straight of the registered corpus, and whether
::  a kept block passes an undefined register as a jump argument (track O4's
::  finding 3: +alias reads the fact of every argument on a live edge with
::  +got:by, so a walked edge with an undefined argument crashes).  The
::  straights are those of rawinvdump.hoon (mono.cache, then nary.cache,
::  after the last poke, in the same order: the index i is O3's index of
::  checks/Ska/RawInvRegData.lean).  Run it as rawinvdump.hoon is run:
::    regport.py aliaskeep.hoon OUT --set all --spec topopt.hoon
::    heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoonreg.sh OUT/test.hoon 1200 > OUT/out.txt
::  Per straight whose raw blocks pass an undefined register (one that is
::  not an argument 0v0 .. n-args - 1, no parameter and no op's product):
::    [%x9 %bad i kind n-args blocks bad cln-bad kept kept-of-bad kept-undef rounds]
::      bad          the labels of the raw blocks that pass one
::      cln-bad      the same after the structural passes of the first round
::                   of +optimize-once (+remove-hops, +remove-useless-branching,
::                   +remove-empty-middle to a fixed point): +alias's input
::      kept         how many blocks +alias's output holds
::      kept-of-bad  the labels of cln-bad that +alias's output holds
::      kept-undef   the labels of +alias's output whose jumps pass a register
::                   that its input does not define (must be ~)
::      rounds       per round of +optimize-once to the fixed point, the
::                   number of blocks of its output that pass an undefined
::                   register; ~ if a round crashed
::  and at the end [%x9 %total straights with-bad cln-bad kept-of-bad kept-undef]
::  (counts of straights).
::
=/  cmds=(list [nam=@tas ovo=*])
  ~
=/  dst
  |=  p=pole
  ^-  (list @uvre)
  ?+  -.p  ~
    %imm  ~[d.p]
    %mov  ~[d.p]
    %inc  ~[d.p]
    %con  ~[d.p]
    %hed  ~[d.p]
    %tal  ~[d.p]
    %spy  ~[d.p]
    %nok  ~[d.p]
    %cal  ~[d.p]
    %caf  ~[d.p]
    %cam  ~[d.p]
    %csl  ~[d.p]
    %csf  ~[d.p]
    %csm  ~[d.p]
  ==
=/  defd
  |=  [n=@ud m=(map @uwoo blob)]
  ^-  (set @uvre)
  =|  a=(set @uvre)
  =/  r=@uvre  0v0
  =.  a
    |-  ^-  (set @uvre)
    ?:  =(r n)  a
    $(a (~(put in a) r), r `@uvre`+(r))
  %-  ~(rep by m)
  |=  [[o=@uwoo b=blob] acc=_a]
  =.  acc  (~(gas in acc) par.b)
  (~(gas in acc) (zing (turn body.b dst)))
=/  bad
  |=  [d=(set @uvre) m=(map @uwoo blob)]
  ^-  (list @ud)
  %+  murn  ~(tap by m)
  |=  [o=@uwoo b=blob]
  =/  as=(list @uvre)  (zing (turn (get-jmps fin.b) jmp-regs))
  ?:  (levy as |=(r=@uvre (~(has in d) r)))  ~
  `(@ud o)
=/  first
  |=  s=straight
  ^-  [(map @uwoo blob) (map @uwoo blob)]
  =/  topo  (bb-topo blocks.s)
  =/  rev  (rev-cfg blocks.s (sy topo))
  =^  [topo=(list @uwoo) rev=(jar @uwoo @uwoo)]  blocks.s
    |-  ^-  [[(list @uwoo) (jar @uwoo @uwoo)] (map @uwoo blob)]
    =^  c-hops=?  blocks.s  (remove-hops blocks.s rev topo)
    =^  c-branch=?  blocks.s  (remove-useless-branching blocks.s)
    =^  c-middle=?  blocks.s  (remove-empty-middle blocks.s)
    ?.  |(c-hops c-branch c-middle)  [[topo rev] blocks.s]
    =.  topo  (bb-topo blocks.s)
    =.  rev  (rev-cfg blocks.s (sy topo))
    $
  [blocks.s +:(alias n-args.s blocks.s rev topo)]
=/  rounds
  |=  s=straight
  ^-  (list @ud)
  =|  out=(list @ud)
  |-  ^-  (list @ud)
  =^  ch=?  s  (optimize-once s)
  =.  out  [(lent (bad (defd n-args.s blocks.s) blocks.s)) out]
  ?.  ch  (flop out)
  $
|-
?~  cmds
  =/  mon=(list [bell straight])  ~(tap by mono.cache.state)
  =/  nar=(list [bell straight])  ~(tap by nary.cache.state)
  =/  all=(list [k=@ud b=bell s=straight])
    %+  weld
      (turn mon |=([b=bell s=straight] [1 b s]))
    (turn nar |=([b=bell s=straight] [0 b s]))
  =|  i=@ud
  =|  tot=[n=@ud wb=@ud cb=@ud kb=@ud ku=@ud]
  |-
  ?~  all
    ~&  [%x9 %total tot]
    0
  =/  s=straight  s.i.all
  =.  n.tot  +(n.tot)
  =/  b0  (bad (defd n-args.s blocks.s) blocks.s)
  ?~  b0  $(all t.all, i +(i))
  =/  f  (mule |.((first s)))
  ?:  ?=(%| -.f)
    ~&  [%x9 %crash i]
    $(all t.all, i +(i))
  =/  [cln=(map @uwoo blob) kep=(map @uwoo blob)]  p.f
  =/  dc  (defd n-args.s cln)
  =/  cb  (bad dc cln)
  =/  kb  (skim cb |=(o=@ud (~(has by kep) (@uwoo o))))
  =/  ku  (bad dc kep)
  =/  rs  (mule |.((rounds s)))
  ~&  :*  %x9  %bad  i  k.i.all  n-args.s  ~(wyt by blocks.s)
          b0  cb  ~(wyt by kep)  kb  ku  ?:(?=(%| -.rs) ~ p.rs)
      ==
  =.  wb.tot  +(wb.tot)
  =?  cb.tot  ?=(^ cb)  +(cb.tot)
  =?  kb.tot  ?=(^ kb)  +(kb.tot)
  =?  ku.tot  ?=(^ ku)  +(ku.tot)
  $(all t.all, i +(i))
=^  p  ..poke  (poke ovo.i.cmds)
$(cmds t.cmds)
