#!/usr/bin/env python3
# sccsclosed.py IN.hoon OUT.hoon [--closure] [--live]
# Track K17 (2026-12-04): is `sccs.cache` closed under `calls` where `+inlined` runs, so that the
# `+scc-of` inside `+inlined` always takes its hit branch and returns `sccs.cache` as it is
# (`SccsClosed`, `inl_pill_closed` of lemmas/Compiler/CompInlinedL3.lean / L4.lean)?
# Writes an instrumented COPY of nock-compilation.hoon (run it with RUNHOON_LIB=OUT.hoon).
#   every call of +scc-of inside +inlined prints  [%k17 hit same]
#     hit  = sccs.cache held the callee before the call
#     same = sccs.cache is the same noun after the call
#   every miss of inl.cache in +inlined prints    [%k17b has]   (has = sccs.cache holds b)
#   --closure: also [%k17c closed] at that point: every key of sccs.cache has every bell of its
#              calls.long-ska entry as a key (the invariant SccsClosed)
#   --live: the three OTHER writers of sccs.cache (+callee-compiled, the two of +poke) drop the
#           sccs they get back, so the check MUST fire.
import sys
src = open(sys.argv[1]).read()
closure = '--closure' in sys.argv
live = '--live' in sys.argv
def rep(old, new, count=1):
    global src
    assert src.count(old) == count, (old, src.count(old))
    src = src.replace(old, new)
rep("""    =^  s=(set bell)  sccs.cache  (scc-of c calls.long-ska sccs.cache)
""", """    =/  k17-old  sccs.cache
    =^  s=(set bell)  sccs.cache  (scc-of c calls.long-ska sccs.cache)
    ~&  [%k17 (~(has by k17-old) c) =(k17-old sccs.cache)]
""")
entry = """  ?^  n=(~(get by inl.cache) b)  [u.n cache]
  ~&  [%k17b (~(has by sccs.cache) b)]
"""
if closure:
    entry += """  ~&  :-  %k17c
      %+  levy  ~(tap by sccs.cache)
      |=  [k=bell *]
      %-  ~(all in (~(gut by calls.long-ska) k ~))
      |=(c=bell (~(has by sccs.cache) c))
"""
rep("""  ?^  n=(~(get by inl.cache) b)  [u.n cache]
""", entry)
if live:
    rep("""    =^  new-scc=(set bell)  sccs.cache.gen
      (scc-of b-callee calls.long-ska sccs.cache.gen)
""", """    =/  new-scc=(set bell)
      -:(scc-of b-callee calls.long-ska sccs.cache.gen)
""")
    rep("""    =^  scc=(set bell)  sccs.cache.state
      (scc-of func calls.long-ska.state sccs.cache.state)
""", """    =/  scc=(set bell)
      -:(scc-of func calls.long-ska.state sccs.cache.state)
""")
    rep("""    =^  scc=(set bell)  sccs.cache.state
      (scc-of b.ovo calls.long-ska.state sccs.cache.state)
""", """    =/  scc=(set bell)
      -:(scc-of b.ovo calls.long-ska.state sccs.cache.state)
""")
open(sys.argv[2], 'w').write(src)
