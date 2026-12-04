::  loopmem.hoon (track K36, 2026-12-04, TEST ONLY): SCCs of two and three members with calls
::  BETWEEN MEMBERS, for an instrumented library that prints every compiled direct call of a
::  `%done` compile (regsoft.py's, `%k34c`: the callee, `sof`, the goal; or loopleaf.py's).
::  %a: the two mutually recursive gates of loopscc.hoon.  %t: three members, two of them a
::  plain tail call of the next member (no `%6` in their nomm).  %u: three members, the tail
::  call under a dynamic hint in one member.  Each is poked by `%full` through its first member
::  on a fresh state.  `RUNHOON_LIB=OUT/lib.hoon runhoon.sh loopmem.hoon 600`.
=/  hc  ..ride
=/  aev
  =>  [s=*@ hc]
  !=
  =<  (ev s)
  |%
  ++  ev  |=(n=@ ?:(=(0 n) & (od (dec n))))
  ++  od  |=(n=@ ?:(=(0 n) | (ev (dec n))))
  --
=/  tri
  =>  [s=*@ hc]
  !=
  =<  (a s)
  |%
  ++  a  |=(n=@ (b n))
  ++  b  |=(n=@ (c +(n)))
  ++  c  |=(n=@ ?:(=(0 n) & (a (dec n))))
  --
=/  tru
  =>  [s=*@ hc]
  !=
  =<  (a s)
  |%
  ++  a  |=(n=@ ~>(%k36a.[n] (b n)))
  ++  b  |=(n=@ (c +(n)))
  ++  c  |=(n=@ ?:(=(0 n) & (a (dec n))))
  --
=/  cmds=(list [nam=@tas fol=^])
  :~  [%a ;;(^ aev)]
      [%t ;;(^ tri)]
      [%u ;;(^ tru)]
  ==
=/  k0  ..poke
|-  ^-  @
?~  cmds  ~&([%k36 %done ~] 0)
~&  [%case nam.i.cmds]
=/  r0  (poke:k0 [%full [5 hc] fol.i.cmds])
$(cmds t.cmds)
