=/  ok  |=(n=* -:(mule |.((validate-ovum n))))
~&  [%valid (ok [%fast & ~]) (ok [%fast | [[/a/b [& 5]] [[%c ~] [[| &] [1 2]]] ~]])]
~&  [%norm =((validate-ovum [%fast | [[/a/b [& 5]] [[%c ~] [[| &] [1 2]]] ~]]) [%fast | [[/a/b [& 5]] [[%c ~] [[| &] [1 2]]] ~]])]
~&  [%cellpath (ok [%fast & [[[[1 2] ~] [& 5]] ~]])]
~&  [%cape2 (ok [%fast & [[/a [2 5]] ~]])]
~&  [%capecell2 (ok [%fast & [[/a [[& 2] 5]] ~]])]
~&  [%badlist (ok [%fast & 5])]
~&  [%badtail (ok [%fast & [[/a [& 5]] 7]])]
~&  [%atomitem (ok [%fast & [5 ~]])]
~&  [%atomsock (ok [%fast & [[/a 5] ~]])]
~&  [%badpath (ok [%fast & [[[%a 3] [& 5]] ~]])]
0
