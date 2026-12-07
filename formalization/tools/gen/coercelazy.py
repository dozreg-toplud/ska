"""`+coerce-lazy` (the arm `s6/comp/$/coerce-lazy`, track L2: the author's patch of `sure-loop`,
`.up`): the nouns of the arm, cut at its parts.

    heavy.sh 4G python3 tools/gen/coercelazy.py

prints the Lean defs `czGate` .. `czArm` (spliced into `lemmas/Compiler/CompCoerceLazy.lean`):
the gate of the `+rep:in` over `lok` (`czGate`), the fold (`czLok`), `+sure-require-look`
(`czSrl`), the trap `sure-loop` (`czLoop`) with the battery of its gate `down` (`czDown`) and the
trap of `ned-up` (`czNut`, the loop of `+from-sure` on the target), the new `gen` (`czX`), the
rolls (`czTail`), the gate body (`czBody`), the bunt (`czBunt`), the hint (`czHint`), the arm."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *


def full(n):
    n = norm(n)
    if n[0] == 'A':
        return n
    return ('C', full(n[1]), full(n[2]))


a = full(arm('s6/comp/$/coerce-lazy'))
g = grab(a, (7, (8, (1, 'bunt'), (1, 'body'), 0, 1), 'hint'), 'arm')
bunt, body, hint = g['bunt'][0], g['body'][0], g['hint'][0]
g = grab(body, (7, (0, 1), 7, (10, (30, 'x'), 0, 1), 'tail'), 'body')
x, tail = g['x'][0], g['tail'][0]
g = grab(x, (7, (0, 1), 8, 'srl', 7, (10, (62, 0, 5), 0, 1), 7, ((0, 4), 0, 3), 8, (1, 0), 8, (1, 'loop'), 9, 2, 0, 1), 'x')
srl, loop = g['srl'][0], g['loop'][0]
g = grab(srl, (7, (0, 1), 8, (9, 1399, 0, 7), 9, 2, 10, (6, 7, (0, 3), 10, (3, 'lok'), 0, 108), 0, 2), 'srl')
lok = g['lok'][0]
g = grab(lok, (8, '*', 9, 2, 10, (6, 7, (0, 3), 8, (1, 0, 0), (1, 'gate'), 0, 1), 0, 2), 'lok')
gate = g['gate'][0]
g = grab(loop, (7, (0, 1), 8, (8, (1, 3), (1, 'down'), 0, 1), '*'), 'loop')
down = g['down'][0]


# the trap of `ned-up`: the one `[8 [0 59] [8 [1 T] [9 2 0 1]]]` in the loop
def nuts(n, out):
    if n[0] != 'C':
        return
    try:
        out.append(grab(n, (8, (0, 59), 8, (1, 'nut'), 9, 2, 0, 1))['nut'][0])
    except AssertionError:
        pass
    nuts(n[1], out)
    nuts(n[2], out)


ns = []
nuts(loop, ns)
assert len(ns) == 1, len(ns)
nut = ns[0]

print('-- the nouns of the arm, cut at its parts (tools/gen/coercelazy.py)\n')
print('/-- The gate of the `+rep:in` over `lok`. -/\ndef czGate : Noun :=\n  %s\n' % lean(gate))
print('/-- The battery of the gate `down` of `sure-loop`: `.up` one level down. -/\ndef czDown : Noun :=\n  %s\n'
      % lean(down))
print('/-- The trap `ned-up` of `sure-loop`: the target at the axis of `.up` (the loop of `+from-sure`). -/\n'
      'def czNut : Noun :=\n  %s\n' % lean(nut))
print('/-- The trap `sure-loop`. -/\ndef czLoop : Noun :=\n  %s\n' % lean(loop, [('czDown', down), ('czNut', nut)]))
print('/-- The `+rep:in` over `lok.sure.laz`. -/\ndef czLok : Noun :=\n  %s\n' % lean(lok, [('czGate', gate)]))
print('/-- `+sure-require-look` of `sure.laz` with the new `lok`. -/\ndef czSrl : Noun :=\n  %s\n'
      % lean(srl, [('czLok', lok)]))
print('/-- The new `gen`: `czSrl`, then `.up` (`~`) and the trap `sure-loop`. -/\ndef czX : Noun :=\n  %s\n'
      % lean(x, [('czSrl', srl), ('czLoop', loop)]))
print('/-- The test `&(?=(~ fork.laz) ?=(~ bond.laz))` and the rolls. -/\ndef czTail : Noun :=\n  %s\n'
      % lean(tail))
print('def czBody : Noun :=\n  %s\n' % lean(body, [('czX', x), ('czTail', tail)]))
print('/-- The bunt of the sample `[ned o laz less]`. -/\ndef czBunt : Noun := %s\n' % lean(bunt)[1:-1])
print('def czHint : Noun :=\n  %s\n' % lean(hint))
print('/-- The arm `+coerce-lazy`. -/\ndef czArm : Noun := %s' % lean(a, [('czBunt', bunt), ('czBody', body),
                                                                         ('czHint', hint)])[1:-1])
