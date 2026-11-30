::  +register-fast crashes on a %fast clue whose parent is [0 0] or [0 1]
::  (README Gaps 16, track F, 2026-11-30): +fast-parent gives ``p for
::  [%0 p=@] with any p, and the child branch takes (cap axis), which crashes
::  on 0 and 1.  The control has the parent [0 3] (no battery: lost, returns).
::
=/  ctl=*  [11 [%fast 1 %foo [0 3] 0] 1 42]
=/  bad=*  [11 [%fast 1 %foo [0 1] 0] 1 42]
~&  %control-start
=^  p  ..poke  (poke [%full 0 ctl])
~&  [%control-returned ?=(^ p)]
~&  %bad-start
=^  q  ..poke  (poke [%full 0 bad])
~&  [%bad-returned ?=(^ q)]
0
