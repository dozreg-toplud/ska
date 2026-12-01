"""The cut of the pill's `+register-template` (`s8/register-template`), track P,
lemmas/Compiler/PokeLinkRegTem.lean.  Only the parts that the proof keeps opaque
are cut out (their runs are not needed: `core` of the regs is written only by
`put:ju`); `has:ju` and `put:ju` stay in `rtBat_eq`, run by `ju_has_gate` and
`ju_put_gate`.  Every part is found by matching the arm against its shape
(`grab`), so a moved or changed arm fails here.  Prints the Lean text that goes
between `-- BEGIN gen rtcut` and `-- END gen rtcut`.

    heavy.sh 4G python3 tools/gen/rtcut.py

    |=  [pax=path tem=sock clue=* reg=regs]   rtArm, its battery rtBat
    ?>  ?=(^ tem)
    =.  tem  (the normalize trap)             rtNorm (its battery rtNormBat)
    ?:  (~(has ju core.reg) pax tem)  reg
    =/  batt=sock  (hed:so tem)               rtHed
    ?>  &(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))
                                              rtTest
    =.  new.reg   [[pax tem clue] new.reg]
    =.  core.reg  (~(put ju core.reg) pax tem)
    =.  arms.reg  (index-arms data.batt pax arms.reg)
                                              rtIdx
    ?.  ?=([* ~] pax)                         rtTail
      reg(batt (~(put ju batt.reg) data.batt pax))
                                              rtBatt
    ?>  (all:ca cape.tem)                     rtAllT
    reg(root (~(put ju root.reg) data.tem pax))
                                              rtRoot

    ++  index-arms                            idxArm, its battery idxBat
      |=  [batt=^ pax=path arms=(jug ^ path)]
      ?:  (~(has ju arms) batt pax)  arms
      |-                                      idxTrap
      =.  arms  (~(put ju arms) batt pax)
      ?.  ?=([^ *] batt)  arms
      =.  arms  $(batt -.batt)
      ?.  ?=(^ +.batt)  arms
      $(batt +.batt)
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

roots, parts = [], []


def cut(parent, pn, shape, docs, what):
    """the parts of `parent` (noun `pn`) that `shape` names, in the order of `docs`"""
    g = grab(pn, shape, what)
    for nm, doc in docs:
        n, ax = g[nm]
        parts.append((nm, parent, ax, n, doc))
    return {k: v[0] for k, v in g.items()}


ra = arm('s8/register-template')
roots.append(('rtArm', 'armtab.«s8/register-template».arm', ra, 'the arm `+register-template`: its gate'))
# a slam of a door's gate on `S`: `[8 [8 [9 * 0 *] 9 * 10 [6 0 *] 0 2] 9 2 10 [6 S] 0 2]`
slam = lambda sam: (8, (8, (9, '*', 0, '*'), 9, '*', 10, (6, 0, '*'), 0, 2), 9, 2, 10, (6, sam), 0, 2)
G = cut('rtArm', ra, (8, (1, '*'), (1, 'rtBat'), 0, 1), [('rtBat', 'the battery of the gate')], 'rtArm')
B = cut('rtBat', G['rtBat'],
        (6, (3, 0, '*'), (7, (10, ('*', 'rtNorm'), 0, 1),
                          6, slam(((0, '*'), 0, '*')), (0, '*'),
                          8, 'rtHed', 6, 'rtTest',
                          (7, (10, ('*', ((0, '*'), (0, '*'), 0, '*'), 0, '*'), 0, 1),
                           7, (10, ('*', slam(((0, '*'), 0, '*'))), 0, 1),
                           7, (10, ('*', 'rtIdx'), 0, 1), 'rtTail'), 0, 0), 0, 0),
        [('rtNorm', 'the normalize trap on `tem`'), ('rtHed', '`(hed:so tem)`'),
         ('rtTest', '`&(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))`'),
         ('rtIdx', '`(index-arms data.batt pax arms.reg)`'), ('rtTail', 'the branch on `?=([* ~] pax)`')], 'rtBat')
# the normalize trap: `=>  [s=tem ..sock]` then the trap `|-` built and run; its battery tests `cape.s`
# (`|`, `&`), then under `~+` recurs on the two halves and joins them
N = cut('rtNorm', B['rtNorm'], (7, ((0, '*'), 0, '*'), 8, (1, 'rtNormBat'), 9, 2, 0, 1),
        [('rtNormBat', 'the battery of the normalize trap')], 'rtNorm')
grab(N['rtNormBat'], (6, (5, (1, 1), 0, 12), (1, 1, 0), 6, (5, (1, 0), 0, 12), (0, 6), 11, ('*', 1, 0),
                      8, (9, 2, 10, (6, (0, 24), 0, 26), 0, 1), 8, (9, 2, 10, (6, (0, 57), 0, 59), 0, 3), '*'), 'rtNormBat')
cut('rtTail', B['rtTail'], (6, '*', (6, 'rtAllT', (10, (2, 'rtRoot'), 0, '*'), 0, 0), 10, (14, 'rtBatt'), 0, '*'),
    [('rtAllT', '`(all:ca cape.tem)`'), ('rtRoot', '`(~(put ju root.reg) data.tem pax)`'),
     ('rtBatt', '`(~(put ju batt.reg) data.batt pax)`')], 'rtTail')

# `+index-arms` (called by `rtIdx`): its gate tests `(~(has ju arms) batt pax)`, else builds and
# runs the trap `|-`, whose battery `idxTrap` puts `batt` to `pax`, then recurs on `-.batt`
# where `batt` is a cell with a cell head, and on `+.batt` where that is a cell
ia = arm('s8/index-arms')
grab(B['rtIdx'], (8, (9, cax('s8/index-arms'), 0, '*'), 9, 2, 10, (6, '*'), 0, 2), 'rtIdx')
roots.append(('idxArm', 'armtab.«s8/index-arms».arm', ia, 'the arm `+index-arms`: its gate'))
I = cut('idxArm', ia, (8, (1, '*'), (1, 'idxBat'), 0, 1), [('idxBat', 'the battery of the gate')], 'idxArm')
I = cut('idxBat', I['idxBat'], (6, (8, (8, (9, '*', 0, '*'), 9, '*', 10, (6, 0, '*'), 0, 2), 9, 2, 10, (6, (0, '*'), 0, '*'), 0, 2),
                                (0, '*'), 8, (1, 'idxTrap'), 9, 2, 0, 1),
        [('idxTrap', 'the battery of the trap')], 'idxBat')
grab(I['idxTrap'], (7, (10, (('*'), slam(((0, '*'), 0, '*'))), 0, 1),
                    6, (6, (3, 0, '*'), (3, 0, '*'), 1, 1),
                    (7, (10, ('*', 9, 2, 10, ('*', 0, '*'), 0, 1), 0, 1), 6, (3, 0, '*'), (9, 2, 10, ('*', 0, '*'), 0, 1), 0, '*'),
                    0, '*'), 'idxTrap')

text = cut_text(roots, parts)
text += 'theorem ana_rtArm : slot? %s ana = some rtArm := by kernel_rfl\n' % lax('s8/register-template')
text += 'theorem ana_idxArm : slot? %s ana = some idxArm := by kernel_rfl\n' % lax('s8/index-arms')
sys.stdout.write(text)
