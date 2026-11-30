::  FastOK (track F4, 2026-11-30): +register-fast returns on tidy clue and
::  product socks at registrations that are well typed with tidy socks, and
::  every sock it stores in core is tidy.  Then three registrations that are
::  not good: an atom for the root map, an untidy registered sock, and an
::  empty path in the root map; each crashes (under mule).
::
=/  tidy
  |=  s=sock
  ^-  ?
  ?@  s  &
  =/  c=*  cape.s
  =/  d=*  data.s
  |-  ^-  ?
  ?@  c  ?:(=(c 1) =(d 0) =(c 0))
  ?@  d  |
  ?:  &(=(-.c 1) =(+.c 1))  |
  &($(c -.c, d -.d) $(c +.c, d +.d))
=/  rok
  |=  r=regs
  ^-  ?
  ?&  %+  levy  ~(tap by core.r)
      |=  [p=path s=(set sock)]
      (levy ~(tap in s) tidy)
    ::
      %+  levy  new.r
      |=  [p=path s=sock *]
      (tidy s)
  ==
=/  show
  |=  [tag=@tas out=[miss=? =regs]]
  ^-  [@tas ? ? @ud @ud @ud]
  :*  tag  miss.out  (rok regs.out)  (lent new.regs.out)
      ~(wyt by core.regs.out)  ~(wyt by batt.regs.out)
  ==
=/  r0=regs  *regs
=/  core1=*  [[1 42] 99]
=/  core2=*  [[0 6] core1]
=/  core3=*  [[0 14] core2]
=/  o1  (register-fast [& [%foo [1 0] 0]] [& core1] r0)
~&  (show %root o1)
=/  o2  (register-fast [& [%bar [0 3] 0]] [& core2] regs.o1)
~&  (show %child o2)
=/  o3  (register-fast [& [%baz [0 3] 0]] [& core3] regs.o2)
~&  (show %grand o3)
=/  r3  regs.o3
::  partly known products, tidy
=/  p4=sock  [[& [& [& |]]] [[0 14] [[0 6] [[1 42] 0]]]]
~&  (show %grand-part (register-fast [& [%baz [0 3] 0]] p4 r3))
=/  p5=sock  [[[& &] [& &]] core2]
~&  (show %child-cellcape (register-fast [& [%bar [0 3] 0]] p5 r3))
=/  p6=sock  [[| &] [0 core1]]
~&  (show %child-lost-batt (register-fast [& [%bar [0 3] 0]] p6 r3))
=/  p7=sock  [[& [& |]] [[0 6] [[1 42] 0]]]
~&  (show %child-part-parent (register-fast [& [%bar [0 3] 0]] p7 r3))
=/  p8=sock  [[& [| &]] [[0 6] [0 99]]]
~&  (show %child-nobatt-parent (register-fast [& [%bar [0 3] 0]] p8 r3))
=/  p9=sock  [[& |] [[0 6] 0]]
~&  (show %child-noparent (register-fast [& [%bar [0 3] 0]] p9 r3))
::  child at a deeper axis of the payload
=/  core7=*  [[0 7] [5 core1]]
~&  (show %child-ax7 (register-fast [& [%qux [0 7] 0]] [& core7] r3))
=/  p10=sock  [[& [| &]] [[0 7] [0 core1]]]
~&  (show %child-ax7-part (register-fast [& [%qux [0 7] 0]] p10 r3))
::  hinted parents in the clue
~&  (show %dad11 (register-fast [& [%bar [11 %x 0 3] 0]] [& core2] r3))
~&  (show %dad11d (register-fast [& [%bar [11 [%x 1 0] 0 3] 0]] [& core2] r3))
~&  (show %dad11bad (register-fast [& [%bar [11 [%x 0 0] 0 3] 0]] [& core2] r3))
::  bad clues and products: each returns gen
~&  (show %void-clue (register-fast %void [& core2] r3))
~&  (show %void-prod (register-fast [& [%bar [0 3] 0]] %void r3))
~&  (show %lost-clue (register-fast [| 0] [& core2] r3))
~&  (show %part-clue (register-fast [[& |] [%bar 0]] [& core2] r3))
~&  (show %atom-clue (register-fast [& 5] [& core2] r3))
~&  (show %insane (register-fast [& [%'FOO' [0 3] 0]] [& core2] r3))
~&  (show %name-cell (register-fast [& [[%foo 7] [1 0] 0]] [& core1] r3))
~&  (show %name-cell2 (register-fast [& [[%bar 2] [0 3] 0]] [& core2] r3))
~&  (show %dad-atom (register-fast [& [%bar 5 0]] [& core2] r3))
~&  (show %dad-bad (register-fast [& [%bar [2 3] 0]] [& core2] r3))
~&  (show %ax0 (register-fast [& [%bar [0 0] 0]] [& core2] r3))
~&  (show %ax1 (register-fast [& [%bar [0 1] 0]] [& core2] r3))
~&  (show %ax2 (register-fast [& [%bar [0 2] 0]] [& core2] r3))
~&  (show %ax6 (register-fast [& [%bar [0 6] 0]] [& core2] r3))
~&  (show %root-part (register-fast [& [%foo [1 0] 0]] [[& |] [[1 42] 0]] r3))
~&  (show %root-atom (register-fast [& [%foo [1 0] 0]] [& 7] r3))
~&  (show %root-atombatt (register-fast [& [%foo [1 0] 0]] [& [7 8]] r3))
~&  (show %root-again (register-fast [& [%foo [1 0] 0]] [& core1] r3))
~&  (show %root-other (register-fast [& [%zot [1 0] 0]] [& [[1 43] 98]] r3))
~&  (show %atom-batt (register-fast [& [%bar [0 3] 0]] [& [6 core1]] r3))
~&  (show %unk-prod (register-fast [& [%bar [0 3] 0]] [| 0] r3))
::  registrations that are not good
=/  try
  |=  [tag=@tas reg=*]
  ^-  [@tas ?]
  =/  r  (mule |.((slum register-fast [[& [%bar [0 3] 0]] [& core2] reg])))
  [tag -.r]
~&  (try %good regs.o1)
~&  (try %root-atom [5 +.regs.o1])
~&  (try %core-atom [root.regs.o1 5 +>.regs.o1])
=/  bad-core  (~(put ju *(jug path sock)) /foo `sock`[[& &] 5])
~&  (try %core-untidy [root.regs.o1 bad-core +>.regs.o1])
=/  bad-root  (~(put ju *(jug * path)) core1 `path`~)
=/  core-e  (~(put ju core.regs.o1) `path`~ `sock`[& core1])
~&  (try %root-empty-path [bad-root core-e +>.regs.o1])
=/  r7  (mule |.((slum register-fast [[& [%qux [0 7] 0]] [& [[0 7] [5 core1]]] [bad-root core-e +>.regs.o1]])))
~&  [%root-empty-path-ax7 -.r7]
0
