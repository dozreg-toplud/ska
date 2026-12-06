"""`+crash-need` (the arm `s6/comp/$/crash-need`, track L1): the gate `[8 [1 BUNT] [1 crnBat] [0 1]]`
and the gate of its `+murn` (`crnG`, the `[8 [1 0] [1 crnG] [0 1]]` inside the battery).

    heavy.sh 4G python3 tools/gen/crashneed.py

prints the Lean defs `crnG`, `crnBat`, `crnArm` (spliced into `lemmas/Compiler/CompMedeLink.lean`)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *


def full(n):
    n = norm(n)
    if n[0] == 'A':
        return n
    return ('C', full(n[1]), full(n[2]))


arm_ = full(arm('s6/comp/$/crash-need'))
# arm = [8 [1 BUNT] [1 BAT] [0 1]]
assert arm_[1] == ('A', 8)
push, rest = arm_[2][1], arm_[2][2]
assert push[0] == 'C' and push[1] == ('A', 1)
q1, bq = rest[1], rest[2]
assert q1[1] == ('A', 1) and bq == ('C', ('A', 0), ('A', 1))
bat = q1[2]


# the gate of the +murn: the one `[8 [1 0] [1 G] [0 1]]` in the battery (the bunt of `x=@uvre`)
def gates(n, out):
    if n[0] != 'C':
        return
    if (n[1] == ('A', 8) and n[2][0] == 'C' and n[2][1] == ('C', ('A', 1), ('A', 0))
            and n[2][2][0] == 'C' and n[2][2][1][0] == 'C' and n[2][2][1][1] == ('A', 1)
            and n[2][2][2] == ('C', ('A', 0), ('A', 1))):
        out.append(n[2][2][1][2])
    gates(n[1], out)
    gates(n[2], out)


gs = []
gates(bat, gs)
assert len(gs) == 1, len(gs)
g = gs[0]

print('def crnG : Noun :=\n  %s\n' % lean(g))
print('def crnBat : Noun :=\n  %s\n' % lean(bat, [('crnG', g)]))
print('def crnArm : Noun :=\n  %s' % lean(arm_, [('crnBat', bat)]))
