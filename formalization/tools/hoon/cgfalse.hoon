::  CgHalts at an arbitrary jets noun is false (track F4, 2026-11-30):
::  +ska-callgraph on a whole subject 0 and a formula with a child %fast hint
::  returns at the registrations regOfP [5 0 0 0 0] = [5 0 0 0 0]?  Control:
::  the same at the empty registrations.
::
=/  core1=*  [[1 42] 99]
=/  core2=*  [[0 6] core1]
=/  f=*  [11 [%fast 1 %bar [0 3] 0] 1 core2]
=/  ok  (mule |.((slum ska-callgraph [[[& 0] f] *memo *regs])))
~&  [%control -.ok]
=/  bad  (mule |.((slum ska-callgraph [[[& 0] f] *memo [5 0 0 0 0]])))
~&  [%root-atom -.bad]
0
