::  gatedtwo.hoon (track O20, 2026-12-06): a straight with the raw invariant
::  of optTotal_of_inv except ReadsIn, and Opt.Gated (track O17), on which
::  +optimize CRASHES (the Lean model's optimizeF does too: witTwo in
::  checks/Ska/OptGatedWitness.lean).  Two edges pass ~ to the parameter
::  0v6 of the join 0w5: 0w3 (0v0 = 0, 0v1 = 1) and 0w4 (0v0 = 1, 0v1 = 0);
::  0wm passes 0v5 = 0 from below a %clq of the atom 5.  The read of 0v6 at
::  0w7 sits on the sides 0v0 = 1 and 0v1 = 1, so each case of the ~ is
::  contradicted by one literal (Gated holds).  The static fold of +alias
::  does not decide the %clq, takes 0 for 0v6 and finds 0w9 dead.  +alias
::  folds the %clq (0wm is dropped), 0v6 takes nothing, and the join meets
::  0v0 and 0v1 into loobeans, so the two re-tests stay, 0w7's test stays
::  and the walk enters 0w9, which passes 0v1i (nothing defines it) to the
::  join 0wa.  %witmix: one gate common to every case (0v0 = 1), but the
::  may-undefined 0v6 (its ~ edge 0wc under 0v0 = 0, its value edge 0wb
::  below a %clq +alias folds) is passed on by 0w3 to the join 0w4, whose
::  other edge 0w2 passes 0v7 = 0: the fold takes 0 for 0v8 and finds 0w7
::  dead, +alias joins nothing with 0 and enters 0w7: crashes too.
=/  j  |=([a=(list (unit @uvre)) t=@uwoo] `jmp`[a t])
=/  mk
  |=  l=(list [@uwoo blob])
  ^-  straight
  [[%this ~] 2 (~(gas by *(map @uwoo blob)) l)]
=/  wittwo=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~ [%brn 0v1 (j ~ 0wk) (j ~ 0w3)]]
      [0w2 ~ ~ [%brn 0v1 (j ~ 0w4) (j ~ 0wl)]]
      [0wk ~ ~ [%don 0v0]]
      [0w3 ~ ~ [%hop (j ~[~] 0w5)]]
      [0w4 ~ ~ [%hop (j ~[~] 0w5)]]
      [0wl ~ ~[[%imm 5 0v4]] [%clq 0v4 (j ~ 0wm) (j ~ 0wn)]]
      [0wm ~ ~[[%imm 0 0v5]] [%hop (j ~[`0v5] 0w5)]]
      [0wn ~ ~ [%don 0v1]]
      [0w5 ~[0v6] ~ [%brn 0v0 (j ~ 0wo) (j ~ 0w6)]]
      [0wo ~ ~ [%bom ~]]
      [0w6 ~ ~ [%brn 0v1 (j ~ 0wp) (j ~ 0w7)]]
      [0wp ~ ~ [%don 0v0]]
      [0w7 ~ ~ [%brn 0v6 (j ~ 0w8) (j ~ 0w9)]]
      [0w8 ~ ~ [%hop (j ~[`0v0] 0wa)]]
      [0w9 ~ ~ [%hop (j ~[`0v1i] 0wa)]]
      [0wa ~[0v7] ~ [%don 0v7]]
  ==
=/  witmix=straight
  %-  mk
  :~  [0w0 ~ ~ [%brn 0v0 (j ~ 0w1) (j ~ 0w2)]]
      [0w1 ~ ~[[%imm 5 0v4]] [%clq 0v4 (j ~ 0wb) (j ~ 0wc)]]
      [0wb ~ ~[[%imm 0 0v5]] [%hop (j ~[`0v5] 0w3)]]
      [0wc ~ ~ [%hop (j ~[~] 0w3)]]
      [0w3 ~[0v6] ~[[%imm 7 0v9]] [%hop (j ~[`0v6] 0w4)]]
      [0w2 ~ ~[[%imm 0 0v7]] [%hop (j ~[`0v7] 0w4)]]
      [0w4 ~[0v8] ~ [%brn 0v0 (j ~ 0wd) (j ~ 0w5)]]
      [0wd ~ ~ [%don 0v0]]
      [0w5 ~ ~ [%brn 0v8 (j ~ 0w6) (j ~ 0w7)]]
      [0w6 ~ ~ [%hop (j ~[`0v0] 0w8)]]
      [0w7 ~ ~ [%hop (j ~[`0v1i] 0w8)]]
      [0w8 ~[0va] ~ [%don 0va]]
  ==
~&  [%o20 %wittwo -:(mule |.((optimize wittwo)))]
~&  [%o20 %witmix -:(mule |.((optimize witmix)))]
0
