::  kiddeep.hoon (track O31, 2026-12-07): a straight with every TotInv clause
::  but ReadsIn and the author's rule (X17's forkGate: both twins 0wx, 0wy
::  are COPY kids of the join 0wu, its value edge 0wg dead, its two ~ edges
::  0wa, 0wk behind 0v0 = 0, the guard 0wv), on which +optimize CRASHES
::  (the Lean model's optimizeF does not return: witDeep4 in
::  checks/Ska/KidPassCheck.lean).  +remove-useless-branching merges the
::  twins (0ww becomes %hop ~ 0wx, 0v7 is read nowhere) and the join's own
::  test of 0v1 (equal sides 0wY, 0wZ); +remove-empty-middle then bypasses
::  the empty join and the empty ~ sides, so the guard 0wv takes its edges
::  straight from the tests 0w1 and 0w2: +alias meets them, learns nothing
::  of 0v0, keeps the kid 0wx, which passes 0v1i (nothing defines it).
::  %one: the same with one ~ edge: +alias's R1 at the one kept predecessor
::  decides the guard, and +optimize returns.
=/  j  |=([a=(list (unit @uvre)) t=@uwoo] `jmp`[a t])
=/  mk
  |=  l=(list [@uwoo blob])
  ^-  straight
  [[%this ~] 2 (~(gas by *(map @uwoo blob)) l)]
=/  witdeep=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v1 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~ [%brn 0v0 (j ~ 0wa) (j ~ 0w3)]]
      [0w2 ~ ~ [%brn 0v0 (j ~ 0wk) (j ~ 0w4)]]
      [0w3 ~ ~ [%brn 0v1 (j ~ 0w5) (j ~ 0wg)]]
      [0w5 ~ ~ [%don 0v0]]
      [0w4 ~ ~ [%don 0v0]]
      [0wg ~ ~ [%hop (j ~[`0v1] 0wu)]]
      [0wa ~ ~ [%hop (j ~[~] 0wu)]]
      [0wk ~ ~ [%hop (j ~[~] 0wu)]]
      [0wu ~[0v7] ~ [%brz 0v1 (j ~ 0wY) (j ~ 0wZ)]]
      [0wY ~ ~ [%hop (j ~ 0wv)]]
      [0wZ ~ ~ [%hop (j ~ 0wv)]]
      [0wv ~ ~ [%brn 0v0 (j ~ 0wE) (j ~ 0ww)]]
      [0wE ~ ~ [%hop (j ~[`0v0] 0wO)]]
      [0ww ~ ~ [%brz 0v7 (j ~ 0wx) (j ~ 0wy)]]
      [0wx ~ ~ [%hop (j ~[`0v1i] 0wO)]]
      [0wy ~ ~ [%hop (j ~[`0v1i] 0wO)]]
      [0wO ~[0v8] ~ [%don 0v8]]
  ==
=/  witone=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0wa) (j ~ 0wb)]]
      [0wa ~ ~ [%hop (j ~[~] 0wu)]]
      [0wb ~ ~ [%brn 0v1 (j ~ 0wc) (j ~ 0wd)]]
      [0wc ~ ~ [%brn 0v1 (j ~ 0we) (j ~ 0wf)]]
      [0wd ~ ~ [%don 0v1]]
      [0we ~ ~ [%don 0v0]]
      [0wf ~ ~ [%hop (j ~[`0v1] 0wu)]]
      [0wu ~[0v5] ~ [%brz 0v1 (j ~ 0wY) (j ~ 0wZ)]]
      [0wY ~ ~ [%hop (j ~ 0wv)]]
      [0wZ ~ ~ [%hop (j ~ 0wv)]]
      [0wv ~ ~ [%brn 0v0 (j ~ 0wE) (j ~ 0ww)]]
      [0wE ~ ~ [%hop (j ~[`0v0] 0wO)]]
      [0ww ~ ~ [%brz 0v5 (j ~ 0wx) (j ~ 0wy)]]
      [0wx ~ ~ [%hop (j ~[`0v1i] 0wO)]]
      [0wy ~ ~ [%hop (j ~[`0v1i] 0wO)]]
      [0wO ~[0v8] ~ [%don 0v8]]
  ==
~&  [%o31 %deep -:(mule |.((optimize witdeep)))]
~&  [%o31 %one -:(mule |.((optimize witone)))]
0
