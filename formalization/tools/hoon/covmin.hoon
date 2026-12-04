::  covmin.hoon (track X8, 2026-12-04, TEST ONLY): the smallest input of each conjunct that
::  leaves a reached pair OUTSIDE a class of the gate (cov.py, cov.txt section 3).  Each case is
::  poked by `%full` on a fresh state; run it for the two libraries of cov.py:
::    heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon runhoon.sh covmin.hoon 600 > OUT/min.out
::    heavy.sh 4G env RUNHOON_LIB=OUT/g2.hoon runhoon.sh covmin.hoon 600 > OUT/ming.out
::    cov.py --sum covmin=OUT/min.out ; cov.py --gate covmin=OUT/ming.out
::  %mean  (OneStat, OneTabCls: `HintAll .. meanKonst`) a `~_` whose trap is computed: a `%mean`
::         with no constant (`meanKonst` none), the one-bell compile of `u` (regcorpus.py's `u4`
::         without the registration)
::  %soft  (OneStat, OneTabCls: `HintAll (SofAtTest .. false)` and `softForm true true`) a soft
::         tail call beside another direct call (`dec`): regcorpus.py's `u7`, its exit made to
::         return `k` so that the known subject `5` runs without a crash
::  %mem   (MemDoneStat: the same two conjuncts) TWO members whose calls to each other are soft:
::         `od` reads `-.j` in one branch, `ev` passes it an atom `j`
=/  hc  ..ride
=/  mean
  =>  [s=*@ hc]
  !=
  =<  (u s)
  |%
  ++  t  |=(a=@ ^-(tank [%leaf (reap a 'x')]))
  ++  u  |=(a=@ ~_((t a) ?:(.=(a 3) !! (dec a))))
  --
=/  soft
  =>  [s=*@ hc]
  !=
  =/  lop
    |=  s=[i=@ j=* k=*]
    ?:(.=(i.s 5) k.s $(i.s .+(i.s), j.s 5, k.s -.j.s))
  (lop [(dec s) [[1 2] 3] 0])
=/  mem
  =>  [s=*@ hc]
  !=
  =<  (ev [s [1 2]])
  |%
  ++  ev  |=(t=[i=@ j=*] ?:(.=(i.t 9) j.t (od [.+(i.t) 5])))
  ++  od  |=(t=[i=@ j=*] ?:(.=(i.t 9) -.j.t (ev [.+(i.t) [j.t j.t]])))
  --
=/  cmds=(list [nam=@tas fol=^])
  :~  [%mean ;;(^ mean)]
      [%soft ;;(^ soft)]
      [%mem ;;(^ mem)]
  ==
=/  k0  ..poke
|-  ^-  @
?~  cmds  ~&([%x8 %done ~] 0)
~&  ^-(* [%case nam.i.cmds])
=/  r0  (poke:k0 [%full [5 hc] fol.i.cmds])
$(cmds t.cmds)
