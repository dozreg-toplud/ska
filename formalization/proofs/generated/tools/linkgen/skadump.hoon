::  skadump.hoon: the compiler's own analysis of its own code.
::  Run by skadump.sh, whose subject is the pill's library core (the outer
::  core, +poke at +23), typed by the type the pill's trap keeps.
::
::  The root is `(poke ovo)` on [core ovo] with the core known except its
::  state (axis 62: four payloads down, the head of the =| state) and the
::  ovum unknown, with no fuel for a fold, so no call is folded (the pill's own
::  +poke gives +ev-fuel; skadump.md section 2 says why the dump does not), and
::  no hot jets, as in the first poke of a pill.  The product is the jam of
::    [root=bell code=(map bell code-entry) calls=(map bell (set bell)) =memo vars=(jug bell bell)]
::  (code, calls, memo and vars of the long-ska the poke leaves; the check reads the first three)
::  printed as ~& chunks of 1024 bits, with its size and +shax.
::
=/  cor  .
=/  dat  .*(cor [10 [62 1 0] 0 1])
=/  bus=sock  [[[& & & & | &] |] [dat 0]]
=/  fol=^  [9 2 10 [6 0 3] 9 23 0 2]
~&  'skadump-begin'
=/  res  (ska-poke [bus fol] *long-ska ~ 0)
~&  'skadump-analysed'
~&  [%bells ~(wyt by code.+.res)]
=/  j=@  (jam [-.-.res code.+.res calls.+.res memo.+.res vars.+.res])
~&  [%bytes (met 3 j)]
=/  h=@  (shax j)
~&  [%shlo `@ux`(con (lsh [7 1] 1) (end 7 h))]
~&  [%shhi `@ux`(con (lsh [7 1] 1) (rsh 7 h))]
=/  n=@  (met 10 j)
=/  i=@  0
|-
?:  =(i n)  0
~&  [%c `@ux`(con (lsh [10 1] 1) (cut 10 [i 1] j))]
$(i +(i))
