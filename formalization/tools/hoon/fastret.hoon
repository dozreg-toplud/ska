::  FastRet (track F7, 2026-12-01): does +register-fast RETURN on every tidy
::  clue and product sock at registrations in RegsGood (four jugs of sets, the
::  paths of root and batt cells, the socks of core tidy cells; keys and new
::  anything)?  Adversarial inputs, each under mule: insane and empty labels,
::  huge numbers in the name, absent parents, the socks [| ~] and [| 0], huge
::  axes (with and without the parent at that axis), long and improper paths
::  in root and batt, junk keys, an atom new, hinted parents.  Each line is
::  [tag returned miss] (miss ~ on a crash).  The last line counts crashes.
::
=/  try
  |=  [clue=* prod=* reg=*]
  ^-  [? (unit ?)]
  =/  r  (mule |.((slum register-fast [clue prod reg])))
  ?:  ?=(%| -.r)  [| ~]
  [& `;;(? -.p.r)]
=/  core1=*  [[1 42] 99]
=/  core2=*  [[0 6] core1]
=/  r0=*  *regs
=/  o1  (register-fast [& [%foo [1 0] 0]] [& core1] *regs)
=/  r1=*  regs.o1
::  a deep noun: axis (peg 3 (bex 300)) exists in it
=/  deep=*
  =/  n=@  300
  =/  x=*  [[7 7] 8]
  |-  ?:  =(0 n)  x
  $(n (dec n), x [x 0])
=/  big=@  (peg 3 (bex 300))
=/  dprod=*  [[0 big] deep]
=/  fore=*  .*(dprod [0 big])
::  registrations with adversarial paths: root maps the parent noun to an insane,
::  long and improper path; core holds tidy socks at those keys
=/  rbad=(jug * *)
  %-  ~(gas ju *(jug * *))
  :~  [core1 /'FOO'/'a b']
      [core1 [1 2]]
      [core1 (reap 50 %x)]
      [fore /deep]
  ==
=/  cbad=(jug * *)
  %-  ~(gas ju *(jug * *))
  :~  [/'FOO'/'a b' [& core1]]
      [[1 2] [& core1]]
      [[1 2] [[& |] [[1 42] 0]]]
      [(reap 50 %x) [| 0]]
      [/deep [& fore]]
      [/deep [| 0]]
      [5 [& 6]]
  ==
=/  bbad=(jug * *)
  %-  ~(gas ju *(jug * *))
  :~  [[1 42] [1 2]]
      [[1 42] /'FOO']
      [7 [3 4]]
  ==
=/  abad=(jug * *)  (~(gas ju *(jug * *)) ~[[5 6] [[1 2] 3]])
=/  ra=*  [rbad cbad bbad abad 5]
=/  rb=*  [rbad cbad bbad abad [1 2 3]]
=/  regsl=(list [@tas *])  ~[[%r0 r0] [%r1 r1] [%ra ra] [%rb rb]]
=/  cases=(list [@tas * *])
  :~  [%root [& [%foo [1 0] 0]] [& core1]]
      [%child [& [%bar [0 3] 0]] [& core2]]
      [%insane [& [%'FOO' [0 3] 0]] [& core2]]
      [%empty-label [& [0 [1 0] 0]] [& core1]]
      [%empty-child [& [0 [0 3] 0]] [& core2]]
      [%digit-first [& [[0 0] [1 0] 0]] [& core1]]
      [%huge-num [& [[%foo (bex 512)] [1 0] 0]] [& core1]]
      [%huge-num-child [& [[%foo (bex 512)] [0 3] 0]] [& core2]]
      [%dash-end [& [%foo- [1 0] 0]] [& core1]]
      [%nonascii [& [(bex 100) [1 0] 0]] [& core1]]
      [%no-parent [& [%bar [0 3] 0]] [& [[0 6] [[1 43] 98]]]]
      [%dunno-clue [| ~] [& core2]]
      [%dunno-prod [& [%bar [0 3] 0]] [| ~]]
      [%dunno-both [| ~] [| ~]]
      [%void-both %void %void]
      [%huge-ax [& [%bar [0 big] 0]] [& core2]]
      [%huge-ax-deep [& [%bar [0 big] 0]] [& dprod]]
      [%huge-ax-deep-part [& [%bar [0 big] 0]] [[& |] [[0 big] 0]]]
      [%huge-ax2 [& [%bar [0 (bex 400)] 0]] [& core2]]
      [%huge-ax3 [& [%bar [0 (dec (bex 400))] 0]] [& core2]]
      [%ax0 [& [%bar [0 0] 0]] [& core2]]
      [%ax1 [& [%bar [0 1] 0]] [& core2]]
      [%improper [& [%bar [0 3] 0]] [& [[0 6] [1 2]]]]
      [%prt-cape [[& [& &]] [%bar [0 3] 0]] [[& [& &]] core2]]
      [%hint-deep [& [%bar [11 %a 11 %b 11 [%spot 1 0] 0 3] 0]] [& core2]]
      [%hint-unsafe [& [%bar [11 [%spot 0 1] 0 3] 0]] [& core2]]
      [%hint-cell [& [%bar [11 [%spot [1 0] [1 1]] 0 3] 0]] [& core2]]
      [%hint-hint [& [%bar [11 [%spot 11 %hunk 1 0] 0 3] 0]] [& core2]]
      [%root-atom [& [%foo [1 0] 0]] [& 7]]
      [%root-dunno-batt [& [%foo [1 0] 0]] [[| &] [0 99]]]
      [%child-atom-batt [& [%bar [0 3] 0]] [& [6 core1]]]
      [%junk-root [& [%bar [0 3] 0]] [& [[0 6] 5]]]
      [%batt-key7 [& [%bar [0 3] 0]] [& [[0 6] [7 [3 4]]]]]
  ==
=/  n-crash=@  0
=/  out=(list [@tas @tas ? (unit ?)])  ~
|-  ^-  @
?~  regsl
  ~&  [%crashes n-crash]
  n-crash
=/  cs  cases
|-  ^-  @
?~  cs
  ^$(regsl t.regsl)
=/  [tag=@tas clue=* prod=*]  i.cs
=/  rr  (try clue prod +.i.regsl)
~&  [-.i.regsl tag rr]
$(cs t.cs, n-crash ?:(-.rr n-crash +(n-crash)))
