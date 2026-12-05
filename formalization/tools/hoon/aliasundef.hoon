::  aliasundef.hoon (track O4, 2026-12-05): +alias reads the fact of every
::  jump argument on a live edge with +got:by (the parameters of a block,
::  "parameters get the joined info of the arguments passed to them").  A
::  jump argument that no op and no parameter defines, on an edge that
::  +alias does not fold away, crashes +optimize.  %undef: block 1 passes
::  0v5, which nothing defines, to the parameter of block 3 (two
::  predecessors, so +remove-hops does not merge it).  %defd: the same with
::  0v5 filled in block 1.  %fold: the undefined argument behind a second
::  test of a register that a %brn already tested (the shape of +bomb under
::  a %next goal): +alias folds the %brz, the block is never walked.
=/  mk
  |=  l=(list [@uwoo blob])
  ^-  straight
  [[%this ~] 1 (~(gas by *(map @uwoo blob)) l)]
=/  j  |=([a=(list (unit @uvre)) t=@uwoo] `jmp`[a t])
=/  undef=straight
  %-  mk
  :~  [0w0 ~ ~ [%brz 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~ [%hop (j ~[`0v5] 0w3)]]
      [0w2 ~ ~[[%imm 0 0v7]] [%hop (j ~[`0v7] 0w3)]]
      [0w3 ~[0v6] ~ [%don 0v6]]
  ==
=/  defd=straight
  %-  mk
  :~  [0w0 ~ ~ [%brz 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~[[%imm 1 0v5]] [%hop (j ~[`0v5] 0w3)]]
      [0w2 ~ ~[[%imm 0 0v7]] [%hop (j ~[`0v7] 0w3)]]
      [0w3 ~[0v6] ~ [%don 0v6]]
  ==
=/  fold=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0w4) (j ~ 0w5)]]
      [0w4 ~ ~ [%bom ~]]
      [0w5 ~ ~ [%brz 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~ [%hop (j ~[`0v5] 0w3)]]
      [0w2 ~ ~[[%imm 0 0v7]] [%hop (j ~[`0v7] 0w3)]]
      [0w3 ~[0v6] ~ [%don 0v6]]
  ==
~&  [%o4 %undef -:(mule |.((optimize undef)))]
~&  [%o4 %defd -:(mule |.((optimize defd)))]
~&  [%o4 %fold -:(mule |.((optimize fold)))]
~&  [%o4 %fold-blocks ~(tap by blocks:(optimize fold))]
0
