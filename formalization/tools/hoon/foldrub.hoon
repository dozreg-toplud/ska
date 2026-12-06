::  foldrub.hoon (track O10, 2026-12-06): a straight with the raw invariant
::  of optTotal_of_inv except ReadsIn, and ReadsIn outside its one
::  fold-dead block (0w7, X10's rule for +param-info), on which +optimize
::  CRASHES (the Lean model's optimizeF does too: witRun in
::  checks/Ska/RawInvRegFold.lean).  0w1 and 0w2 are equal, so
::  +remove-useless-branching makes 0w0 hop to 0w1; 0w3 then has ONE
::  predecessor, +alias refines 0v1 to 0 there and folds 0w3's test, so
::  0w5 (which passed 0v1 to the parameter 0v2 of 0w6) is not walked, 0v2
::  takes nothing from 0w4's ~, 0w6's test stays, and 0w7 passes 0v1i,
::  which nothing defines, to the parameter of the join 0wa.  %wit: the
::  same with [%don 0v1i] at 0w7 (returns).  %witwalk: 0w6 is fold-dead
::  (0v2 takes 0 from 0w1, the ~ of 0w2 is skipped), but +alias knows 0v1
::  is the atom 5, folds the %clq of 0w8 to 0w2, 0v2 takes nothing, and the
::  walk enters 0w6, which passes 0v1i to the join 0w7: crashes too.
=/  mk
  |=  l=(list [@uwoo blob])
  ^-  straight
  [[%this ~] 2 (~(gas by *(map @uwoo blob)) l)]
=/  j  |=([a=(list (unit @uvre)) t=@uwoo] `jmp`[a t])
=/  witrun=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~ [%brn 0v1 (j ~ 0w3) (j ~ 0w9)]]
      [0w2 ~ ~ [%brn 0v1 (j ~ 0w3) (j ~ 0w9)]]
      [0w3 ~ ~ [%brn 0v1 (j ~ 0w4) (j ~ 0w5)]]
      [0w4 ~ ~ [%hop (j ~[~] 0w6)]]
      [0w5 ~ ~ [%hop (j ~[`0v1] 0w6)]]
      [0w6 ~[0v2] ~ [%brn 0v2 (j ~ 0w7) (j ~ 0w8)]]
      [0w7 ~ ~ [%hop (j ~[`0v1i] 0wa)]]
      [0w8 ~ ~ [%hop (j ~[`0v0] 0wa)]]
      [0w9 ~ ~ [%don 0v1]]
      [0wa ~[0v3] ~ [%don 0v3]]
  ==
=/  wit=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~ [%brn 0v1 (j ~ 0w3) (j ~ 0w9)]]
      [0w2 ~ ~ [%brn 0v1 (j ~ 0w3) (j ~ 0w9)]]
      [0w3 ~ ~ [%brn 0v1 (j ~ 0w4) (j ~ 0w5)]]
      [0w4 ~ ~ [%hop (j ~[~] 0w6)]]
      [0w5 ~ ~ [%hop (j ~[`0v1] 0w6)]]
      [0w6 ~[0v2] ~ [%brn 0v2 (j ~ 0w7) (j ~ 0w8)]]
      [0w7 ~ ~ [%don 0v1i]]
      [0w8 ~ ~ [%don 0v0]]
      [0w9 ~ ~ [%don 0v1]]
  ==
=/  witwalk=straight
  :-  [%this ~]
  :-  1
  %-  ~(gas by *(map @uwoo blob))
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0w8) (j ~ 0w9)]]
      [0w8 ~ ~[[%imm 5 0v1]] [%clq 0v1 (j ~ 0w1) (j ~ 0w2)]]
      [0w9 ~ ~ [%bom ~]]
      [0w1 ~ ~ [%hop (j ~[`0v0] 0w3)]]
      [0w2 ~ ~ [%hop (j ~[~] 0w3)]]
      [0w3 ~[0v2] ~ [%brn 0v2 (j ~ 0w5) (j ~ 0w6)]]
      [0w5 ~ ~ [%hop (j ~[`0v0] 0w7)]]
      [0w6 ~ ~ [%hop (j ~[`0v1i] 0w7)]]
      [0w7 ~[0v3] ~ [%don 0v3]]
  ==
~&  [%o10 %witrun -:(mule |.((optimize witrun)))]
~&  [%o10 %witwalk -:(mule |.((optimize witwalk)))]
~&  [%o10 %wit -:(mule |.((optimize wit)))]
0
