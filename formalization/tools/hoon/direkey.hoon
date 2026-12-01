::  direkey.hoon (track P7): %dire on a bell that is not a key of code
::  (fresh state, code empty).  DireGood6 says: when +scc-of and
::  +compile-unary return, the bell is a key.  Expect a crash after %d0.
=/  b=bell  [[& 42] [0 1]]
~&  [%d0 b (~(has by code.long-ska.state) b)]
=/  sc  (scc-of b calls.long-ska.state sccs.cache.state)
~&  [%d1 -.sc]
=^  p  ..poke  (poke [%dire b &])
~&  [%d2 p]
0
