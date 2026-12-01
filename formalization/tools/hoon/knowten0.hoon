::  P15 (2026-12-01): +know on a `%10` at axis 0, against the model
::  `Bake.knowGo` (lemmas/Ska/Know.lean).  With an unknown subject `[| ~]`
::  both operands of `[%10 [0 [%0 1]] [%0 1]]` have the sock `[| ~]` and the
::  provenance `1`: `+darn:so` returns (both socks unknown) and `+edit:pi`
::  runs `(cap 0)`.  The model has `Pi.edit (A 1) 0 (A 1) = A 0` and returns.
::    [%p15 %ax1 &]           the same nomm at axis 1: returns
::    [%p15 %ax0 |]           axis 0, provenance 1: the Hoon crashes
::    [%p15 %ax0-nosrc &]     axis 0, operands `[%4 %0 1]` (provenance ~): returns
=/  dat  |=(b=bell `(unit datum)`~)
=/  res  |=([b=bell k=sock] b)
=/  r1  (mule |.((know `nomm`[%10 [1 [%0 1]] [%0 1]] `sock`[| ~] dat res)))
~&  [%p15 %ax1 -.r1]
=/  r0  (mule |.((know `nomm`[%10 [0 [%0 1]] [%0 1]] `sock`[| ~] dat res)))
~&  [%p15 %ax0 -.r0]
=/  r2  (mule |.((know `nomm`[%10 [0 [%4 %0 1]] [%4 %0 1]] `sock`[| ~] dat res)))
~&  [%p15 %ax0-nosrc -.r2]
0
