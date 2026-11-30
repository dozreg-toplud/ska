"""The cut of the `%fast` branch of the pill's `+poke` (`s2/poke/$`), of the
arms it calls that no file has cut yet (`+ska-cole-restore`, `+dif-ju`), and
of the mold `ovum` on a `%fast` (`s4/ovum` with `s16/list`, `s16/lest`,
`s15/path`, `s15/knot`, `s11/sock`, `s11/cape`), track P,
lemmas/Compiler/PokeLinkFast.lean.  The item mold is `[pax=(lest knot) =sock]`
(the Hoon since 8a6925ef: a `%fast` path is not empty); the roll's step gate
still has the sample `[[pax=path tem=sock] =_reg]`, whose bunt slams `path`.
Every part is found by matching the arm against its shape (`grab`), so a
moved or changed arm fails here.  Prints the Lean text that goes between
`-- BEGIN gen fastcut` and `-- END gen fastcut`.

    heavy.sh 4G python3 tools/gen/fastcut.py

    %fast                                   fsB, the branch
      =/  old  core.jets.long-ska.state     fsOld (then fsT, fsU, fsV: the rest past each push)
      =/  reg  ?:(reset.ovo *regs [root core batt arms ~]:jets..)   fsReg
      =.  reg  (roll p.ovo |=([[pax tem] =_reg] (register-template pax tem ~ reg)))
                                            fsRoll, its gate fsGate (bunt fsBunt, battery fsStep)
      =.  jets.long-ska.state  ..           fsEdit
      =/  cole  call.cole.jets..            fsCole
      =.  long-ska.state  ?:  reset.ovo     fsLon
          (ska-cole-restore ..)             fsRest
        long-ska.state(pend.jets ((uni-ju pend..) ((dif-ju core.reg) old)))
                                            fsElse, fsPend (fsUj, fsDif)
      =?  nary .. =?  sure ..  [~ ..poke]   fsTail, the test fsTest

    +dif-ju: |*  a  |*  b                   djArm, djBatA, djBatB
      =/  c  (~(dif by a) b)  =/  i  (~(int by b) a)  ?:  =(~ i)  c
      %-  ~(rep by i)                       djRep
      |=  [[p q] =_c]                       djSam, djStep
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

FAST, JETS = cord('fast'), cord('jets')
roots, parts = [], []


def root(nm, path, doc, eq=True):
    n = arm(path)
    roots.append((nm, 'armtab.«%s».arm' % path, n, doc, eq))
    return n


def cut(parent, pn, shape, docs, what):
    """the parts of `parent` (noun `pn`) that `shape` names, in the order of `docs`"""
    g = grab(pn, shape, what)
    for nm, doc in docs:
        n, ax = g[nm]
        parts.append((nm, parent, ax, n, doc))
    return {k: v[0] for k, v in g.items()}


def gate(parent, pn, bnm, doc, bunt='*'):
    """`[8 [1 bunt] [1 bat] 0 1]`: a gate built with its battery `bnm`"""
    return cut(parent, pn, (8, (1, bunt), (1, bnm), 0, 1), [(bnm, doc)], parent)[bnm]


# the %fast branch of +poke
pb = root('fsPoke', 's2/poke/$', 'the battery of the gate `+poke`', False)
g = cut('fsPoke', pb, (8, '*', 6, (5, (1, JETS), 0, 4), '*', 6, (5, (1, FAST), 0, 4), 'fsB', '*'),
        [('fsB', 'the `%fast` branch')], 'dispatch')
B = cut('fsB', g['fsB'], (8, 'fsOld', 8, 'fsReg', 'fsT'),
        [('fsOld', '`=/ old core.jets.long-ska.state`'),
         ('fsReg', '`=/ reg ?:(reset.ovo *regs [root core batt arms ~]:jets..)`'),
         ('fsT', 'the branch past `reg`')], 'fsB')
B.update(cut('fsT', B['fsT'], (7, (10, (2, 'fsRoll'), 0, 1), 'fsU'),
             [('fsRoll', 'the `+roll` of `p.ovo` with the gate of `+register-template`'),
              ('fsU', 'the branch past the roll')], 'fsT'))
B.update(cut('fsU', B['fsU'], (7, (10, ('*', 'fsEdit'), 0, 1), 8, 'fsCole', 'fsV'),
             [('fsEdit', 'the edit of `root core batt arms` of the jets from `reg`'),
              ('fsCole', '`=/ cole call.cole.jets.long-ska.state`'),
              ('fsV', 'the branch past `cole`')], 'fsU'))
B.update(cut('fsV', B['fsV'], (7, (10, ('*', 'fsLon'), 0, 1), 'fsTail'),
             [('fsLon', '`=. long-ska.state ?: reset.ovo ..`'),
              ('fsTail', 'the four `=?` and `[~ ..poke]`')], 'fsV'))
R = cut('fsRoll', B['fsRoll'], (8, (9, cax('s15/roll'), 0, '*'), 9, 2, 10, (6, (0, '*'), 'fsGate'), 0, 2),
        [('fsGate', 'the step gate')], 'fsRoll')
G = cut('fsGate', R['fsGate'], (7, (0, 3), 8, 'fsBunt', (1, 'fsStep'), 0, 1),
        [('fsBunt', 'the bunt of its sample'), ('fsStep', 'its battery: `(register-template pax tem ~ reg)`')], 'fsGate')
grab(G['fsStep'], (8, (9, cax('s8/register-template'), 0, '*'), 9, 2, 10, (6, (0, '*'), (0, '*'), (7, (0, 3), 1, 0), 0, '*'), 0, 2),
     'fsStep')
L = cut('fsLon', B['fsLon'], (6, (0, '*'), 'fsRest', 'fsElse'),
        [('fsRest', '`(ska-cole-restore long-ska.state ~(key by jets-hot.state))`'),
         ('fsElse', '`long-ska.state(pend.jets ..)`')], 'fsLon')
grab(L['fsRest'], (8, (9, cax('s8/ska-cole-restore'), 0, '*'), 9, 2, 10, (6, '*'), 0, 2), 'fsRest')
E = cut('fsElse', L['fsElse'], (10, ('*', 'fsPend'), 0, '*'),
        [('fsPend', '`((uni-ju pend.jets..) ((dif-ju core.reg) old))`')], 'fsElse')
P = cut('fsPend', E['fsPend'], (8, 'fsUj', 9, 2, 10, (6, 7, (0, 3), 'fsDif'), 0, 2),
        [('fsUj', '`(uni-ju pend.jets..)`'), ('fsDif', '`((dif-ju core.reg) old)`')], 'fsPend')
grab(P['fsUj'], (8, (9, cax('s8/uni-ju'), 0, '*'), 9, 2, 10, (6, 0, '*'), 0, 2), 'fsUj')
grab(P['fsDif'], (8, (8, (9, cax('s8/dif-ju'), 0, '*'), 9, 2, 10, (6, 0, '*'), 0, 2), 9, 2, 10, (6, 0, '*'), 0, 2), 'fsDif')
q = lambda: (10, ('*', 6, 'fsTest', (1, 0), 0, '*'), 0, 1)
cut('fsTail', B['fsTail'], (7, q(), 7, q(), 7, q(), 7, q(), (1, 0), 0, '*'),
    [('fsTest', '`!=(cole call.cole.jets.long-ska.state)`')], 'fsTail')

# +ska-cole-restore and +dif-ju
cr = root('crsArm', 's8/ska-cole-restore', 'the arm `+ska-cole-restore`')
C = gate('crsArm', cr, 'crsBat', 'the battery of `+ska-cole-restore`')
grab(C, (7, (10, ('*', 1, 0, 0), 0, 1), 7, (10, ('*', 1, 0), 0, 1), 8, (9, cax('s8/ska-cole-update'), 0, 7), 9, 2, 10,
         (6, '*'), 0, 2), 'crsBat')
dj = root('djArm', 's8/dif-ju', 'the arm `+dif-ju`: the wet gate on `a`')
DA = gate('djArm', dj, 'djBatA', 'the battery of the gate on `a`: the wet gate on `b`', 0)
DB = cut('djBatA', DA, (8, (0, 6), (1, 'djBatB'), 0, 1), [('djBatB', 'the battery of the gate on `b`')], 'djBatA')
# the gate on `b`: `c` (`dif:by`) and `i` (`int:by`) pushed, `?:(=(~ i) c ..)`, the `+rep:by` of `i`
DR = cut('djBatB', DB['djBatB'], (8, '*', 8, '*', 6, (5, (1, 0), 0, 2), (0, 6), 'djRep'),
         [('djRep', 'the `+rep:by` of `i` with the step gate')], 'djBatB')
cut('djRep', DR['djRep'], (8, '*', 9, 2, 10, (6, 7, (0, 3), 8, 'djSam', (1, 'djStep'), 0, 1), 0, 2),
    [('djSam', 'the bunt of the sample of the step gate'), ('djStep', 'the battery of the step gate')], 'djRep')

# the mold ovum on a %fast
om = root('omArm', 's4/ovum', 'the arm `ovum` of the validating core: the mold')
OB = gate('omArm', om, 'omBat', 'the battery of the mold `ovum`')
O = cut('omBat', OB, (8, (6, '*', 'omFull', 6, '*', 'omJets', 6, '*', 'omDire', 'omFast'), 8, (5, (0, 14), 0, 2), 0, 6),
        [('omFull', 'its `%full` branch'), ('omJets', 'its `%jets` branch'), ('omDire', 'its `%dire` branch'),
         ('omFast', 'its `%fast` branch')], 'omBat')
F = cut('omFast', O['omFast'], ((6, (5, (0, 12), 1, FAST), (1, FAST), 0, 0), 'omReset', 8,
                                (7, (0, 7), 8, (9, cax('s16/list'), 0, '*'), 9, 2, 10, (6, 7, (0, 3), 8, (1, '*'), (1, 'omPair'), 0, 1), 0, 2),
                                9, 2, 10, (6, 0, '*'), 0, 2),
        [('omReset', 'the mold `?` on `reset`'), ('omPair', 'the battery of the item mold `[pax=(lest knot) =sock]`')],
        'omFast')
# the item mold: `(lest knot)` built from layer 1's `+lest` and layer 2's `+knot`, slammed on the head;
# the mold `sock` on the tail
PG = grab(F['omPair'], (8, ((8, (7, (0, 7), 8, (9, cax('s16/lest'), 0, 'l1Ax'), 9, 2, 10,
                             (6, 7, (0, 3), 9, cax('s15/knot'), 0, 'l2Ax'), 0, 2), 9, 2, 10, (6, 0, 28), 0, 2),
                       8, (7, (0, 7), 9, cax('s11/sock'), 0, 'sockAx'), 9, 2, 10, (6, 0, 29), 0, 2),
                   8, (5, (0, 14), 0, 2), 0, 6), 'omPair')
# +lest: the default item gate, then the builder; the builder's bunt `[i t]`, the mold on a cell:
# the item mold on `i`, `(list item)` (from layer 1's `+list`) on `t`
le = root('lestArm', 's16/lest', 'the arm `+lest` of layer 1: the mold builder')
LA = cut('lestArm', le, (8, (8, (1, 0), (1, '*'), 0, 1), (1, 'lestBld'), 0, 1),
         [('lestBld', 'the battery of the builder `+lest`')], 'lestArm')
LB = cut('lestBld', LA['lestBld'], (8, ((0, 26), 7, (8, (9, cax('s16/list'), 0, 7), 9, 2, 10, (6, 0, 14), 0, 2), 0, 6),
                                     (1, 'lestMold'), 0, 1),
         [('lestMold', 'the battery of the mold `(lest item)`')], 'lestBld')
grab(LB['lestMold'], (8, ((8, (0, 30), 9, 2, 10, (6, 0, 28), 0, 2),
                          8, (7, (0, 7), 8, (9, cax('s16/list'), 0, 7), 9, 2, 10, (6, 0, 14), 0, 2), 9, 2, 10, (6, 0, 29), 0, 2),
                      8, (5, (0, 14), 0, 2), 0, 6), 'lestMold')
pa = root('pathArm', 's15/path', 'the arm `+path` of layer 2: the mold')
PB = gate('pathArm', pa, 'pathBat', 'the battery of the mold `path`', 0)
grab(PB, (8, (8, (7, (0, 7), 8, (9, cax('s16/list'), 0, 3), 9, 2, 10, (6, 7, (0, 3), 9, cax('s15/knot'), 0, 1), 0, 2),
              9, 2, 10, (6, 0, 14), 0, 2), 8, (5, (0, 14), 0, 2), 0, 6), 'pathBat')
ka = root('knotArm', 's15/knot', 'the arm `+knot` of layer 2: the mold')
gate('knotArm', ka, 'knotBat', 'the battery of the mold `knot`', 0)
sa = root('sockArm', 's11/sock', 'the arm `+sock`: the mold')
SB = gate('sockArm', sa, 'sockBat', 'the battery of the mold `sock`')
grab(SB, (8, (6, (3, 0, 6), ((8, (7, (0, 7), 9, cax('s11/cape'), 0, 1), 9, 2, 10, (6, 0, 28), 0, 2), 0, 13), '*'),
          8, (5, (0, 14), 0, 2), 0, 6), 'sockBat')
ca = root('capeArm', 's11/cape', 'the arm `+cape`: the mold')
CB = gate('capeArm', ca, 'capeBat', 'the battery of the mold `cape`')
grab(CB, (8, (6, (3, 0, 6), ((8, (7, (0, 7), 9, cax('s11/cape'), 0, 1), 9, 2, 10, (6, 0, 28), 0, 2),
              8, (7, (0, 7), 9, cax('s11/cape'), 0, 1), 9, 2, 10, (6, 0, 29), 0, 2), '*'),
          8, (5, (0, 14), 0, 2), 0, 6), 'capeBat')

assert cells(g['fsB']) == 288, cells(g['fsB'])
text = cut_text(roots, parts)
lib = slot(15, ('R', 'cor'))


def spine(target, what):
    """the axis `2^k - 1` of `corLib` (the library under the state) that holds `target`"""
    for k in range(1, 64):
        if eqn(slot(2 ** k - 1, lib), target):
            return 2 ** k - 1
    raise AssertionError('%s: not on the spine of corLib' % what)


sax = PG['sockAx'][0][1]
assert eqn(slot(sax, lib), slot(spine(slot(sax, lib), 's11'), lib))
assert eqn(slot(cax('s11/sock'), slot(sax, lib)), sa), 'the core of +sock'
text += ('\n/-- the core of the molds `sock` and `cape`: axis `%d` of `corLib`. -/\n'
         'def vS11 : Noun := (slot? %d corLib).getD (A 0)\n\n' % (sax, sax))
text += 'theorem corLib_vS11 : slot? %d corLib = some vS11 := by kernel_rfl\n' % sax
l1 = spine(('R', 'layer1'), 'layer1')
assert PG['l1Ax'][0][1] == l1, 'the item mold reads layer 1 at the spine'
assert eqn(slot(PG['l2Ax'][0][1], lib), ('R', 'layer2')), 'the item mold reads layer 2'
text += 'theorem corLib_layer1 : slot? %d corLib = some layer1 := by kernel_rfl\n' % l1
for nm, core, path in [('ana_crsArm', 'ana', 's8/ska-cole-restore'), ('ana_djArm', 'ana', 's8/dif-ju'),
                       ('vcore_omArm', 'vcore', 's4/ovum'), ('layer1_lestArm', 'layer1', 's16/lest'),
                       ('layer2_pathArm', 'layer2', 's15/path'),
                       ('layer2_knotArm', 'layer2', 's15/knot'), ('vS11_sockArm', 'vS11', 's11/sock'),
                       ('vS11_capeArm', 'vS11', 's11/cape')]:
    text += 'theorem %s : slot? %s %s = some %s := by kernel_rfl\n' % (nm, lax(path), core, nm.split('_')[1])
text += 'theorem bFast_fsB : bFast = fsB := by kernel_rfl\n'
sys.stdout.write(text)
