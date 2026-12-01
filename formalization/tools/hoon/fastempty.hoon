::  A %fast poke with the empty path (the mold of +validate-ovum keeps it,
::  PathN ~) puts ~ in batt.jets; a later %full whose formula registers a
::  child of that core at parent axis 7 then makes +register-fast build the
::  path [%kid ~], and the ?> of +register-template (a one-element path is a
::  root, the template must be fully known) fails.  Control: the same with
::  the path /mm.
::
=/  par=*  [[1 42] 99]
=/  tmm=sock  [& par]
=/  f=*  [11 [%fast 1 %kid [0 7] 0] 1 [[0 6] [5 par]]]
=/  ok  (mule |.((poke:(poke [%fast | ~[[/mm tmm]]]) [%full 0 f])))
~&  [%control-mm -.ok]
=/  st0  state
=^  q  ..poke  (poke [%fast | ~[[`path`~ tmm]]])
~&  [%fast-empty-path-accepted (~(get ju batt.jets.long-ska.state) [1 42])]
=/  bad  (mule |.((poke [%full 0 f])))
~&  [%full-after-empty-path -.bad]
0
