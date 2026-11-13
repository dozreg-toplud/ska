#!/usr/bin/env python3
"""gen.py N M OUT: a synthetic vast-style grammar of N mutually recursive
rules, each a +stew of M alternatives, in a door with a sample, with +knee
recursion and %memo.%core traps as vast has; writes OUT.hoon (a probe
gate) and OUT.txt (input lines)."""
import sys, random
N, M, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
random.seed(N * 1000 + M)
L = "abcdefghijklmnopqrstuvwxyz"
arms = []
for i in range(N):
    alts = []
    for j in range(M):
        c = L[j]
        k = random.randrange(4)
        a, b = random.randrange(N), random.randrange(N)
        if j == 0:   # a leaf alternative so every rule terminates
            body = "(cook |=(a=@ [%%l%d a]) (just '%s'))" % (i, c)
        elif k == 0:
            body = ";~(pfix (just '%s') (stag %%p%d r%d))" % (c, i, a)
        elif k == 1:
            body = ";~(pfix (just '%s') ;~(plug r%d r%d))" % (c, a, b)
        elif k == 2:
            body = ";~(pfix (just '%s') (stag %%s%d (star r%d)))" % (c, i, a)
        else:
            body = ";~(pfix (just '%s') ;~(pose (ifix [pal par] r%d) (easy ~)))" % (c, a)
        alts.append("        :-  '%s'  %s" % (c, body))
    arms.append("  ++  r%d\n    %%+  knee  *noun  |.  ~>  %%memo.%%core\n    %%-  stew\n    ^.  stet  ^.  limo\n    :~\n%s\n    ==" % (i, "\n".join(alts)))
src = """=>  |%%
    ++  gram
      =+  [bug=`?`| wer=*path]
      |%%
%s
      --
    --
|=  txt=@t
=/  l=(list @t)  (to-wain:format txt)
=|  acc=@
|-  ^-  @
?~  l  acc
$(l t.l, acc (add acc (mug (rush i.l r0:gram))))
""" % "\n".join("    " + ln for a in arms for ln in a.split("\n"))
open(out + ".hoon", "w").write(src)
# inputs: mostly leaves and short forms
lines = ["a"] * 50 + ["%sa" % L[j] for j in range(1, M)] * 10
open(out + ".txt", "w").write("\n".join(lines))
