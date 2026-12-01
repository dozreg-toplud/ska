"""The cut of the pill's `+bake-graph` (`s8/bake-graph`) and of the arms it
calls that no file has cut yet (`+norm-sock`, `+uni-sock`, `+know`), track P,
lemmas/Compiler/BakeCut.lean.  Every part is found by matching the arm against
its shape (`grab`), so a moved or changed arm fails here; the batteries of the
inner cores are checked against the arm table (`same`).  Prints the Lean text
that goes between `-- BEGIN gen bakecut` and `-- END gen bakecut`.

    heavy.sh 4G python3 tools/gen/bakecut.py

WHICH INNER CORE IS WHICH (read off the Nock; `P` = `s8/bake-graph/$`):

    P/^0        the gate `pick`                          bgPickBat
    P/^0/$/^0   the gate of its `~(rep in ..)`           bgPkGB
    P/^1        the gate `idc` (`[0 12]`: its `c`)       bgIdcBat
    P/^2        the worklist `|-`                        bgWork
    P/^2/$/^0   the trap of the print (`sell !>`: it quotes the types of the
                state, more than 10^6 cells; never run)  bgPrTrap
    P/^2/$/^0/$/^0  the gate of the print's `skim`       (inside bgPrTrap)
    P/^2/$/^1   the gate `res` of the final pass         bgResBat
    P/^2/$/^2   the MOLD `[=nomm calls=(set bell) seek=cape]`: the value mold of
                `out=(map bell ..)` in the bunt of the final gate's sample
                (`$:(map bell MOLD)`); built, never slammed  bgVarMold
    P/^2/$/^3   the gate of the final `~(rep by bak.st)` bgFinGB
    P/^2/$/^4   the gate of the `roll` over the sites    bgNewGB
    (no table row) the gate of the `roll` over the touched callees: bgTouchGB,
                found by shape in the step; and inside it the gate
                `|=([k=sock acc=_i.ks] (purr:so k acc))` of the meet, bgMeetGB
    s8/know/$/^0      the trap `|.` of `+know` (its `loop`)   kwTrap
    s8/know/$/^0/$/^0 the trap of the `mole` of its `%10` case (inside kwN10)
    s15/by/val        the arm `+val:by`                       bvArm, its trap bvLoop
    s15/map           the arm `+map`: mapArm, its builder mapBuilder (`s15/map/$`), the mold
                      `(map key value)` mapMold (`s15/map/$/^0/$`); `s16/tree` and `s16/pair`
                      the same: treeArm, treeBuilder, treeMold, pairArm, pairBuilder, pairMold

THE GATE (`frozen` is `|` in this pill: `[8 [1 1]]`, `bake:bake-mode` exists;
`fold` of `+know` is `&`: `[8 [1 0]]`):

    |=  [root=bell dat=$-(bell (unit datum)) jetted=$-(bell ?) vars=(jug bell bell)]
                                              bgArm, its battery bgBat
    =/  pick  |=  [c=bell k=sock]             bgPickBat
      ?.  (huge:so less.c k)  ~               bgPkFit
      %-  ~(rep in (~(get ju vars) c))        bgPkDoor (bgPkGet)
      |=  [v=bell best=(unit bell)]           bgPkGB
      ?.  (huge:so less.v k)  best            bgPgFit
      ?~  best  `v
      ?:  (huge:so less.u.best less.v)  `v    bgPgMore
      best
    =/  idc  |=([c=bell k=sock] c)            bgIdcBat
    =/  frozen=?  ..  =|  st  ..
    =.  bak.st  (~(put by bak.st) root less.root)   bgBak0
    =.  fix.st  (~(put in fix.st) root)             bgFix0
    =/  q  ~[root]  =/  qs  [root ~ ~]
    |-                                        bgWork
    ?~  q                                     bgEnd: the print `psF` of bgFin
      =/  res  |=  [c=bell k=sock]            bgResBat
      %-  ~(rep by bak.st)                    bgFinDoor
      |=  [[t=bell s=sock] out=(map ..) =_vars]   bgFinBunt (bgVarMold), bgFinGB
      =/  d=datum  (need (dat t))             bgFgNeed
      =/  [=nomm sites=(list site)]  (know nomm.d s dat res)   bgFgKnow
      =/  v=bell  [s fol.t]
      :-  (~(put by out) v [nomm (silt (turn sites ..)) seek.d])   bgFgOut (the gate of the `turn`: bgFgTurnGB)
      (~(put ju vars) t v)                    bgFgVars
    =/  cur  i.q  =/  rest  t.q               bgStep
    =.  qs  (~(del in qs) cur)                bgDelQs
    =/  sites  sites:(know nomm:(need (dat cur)) (~(got by bak.st) cur) dat idc)
                                              bgSites
    =.  evals.st  +(evals.st)
    =/  new  %+  roll  sites  |=  [s=site new=..]   bgNewRoll, its gate bgNewGB
    =/  new-bells  ~(key by new)              bgKey
    =/  prev  (~(gut by out.st) cur ~)        bgPrev
    =.  out.st  (~(put by out.st) cur new-bells)    bgOutPut
    =/  touched  (~(uni in prev) new-bells)   bgTouched
    =^  changed  st  %+  roll  ~(tap in touched)    bgTouchRoll (bgTap)
      |=  [c=bell changed=(list bell) =_st]   bgTouchGB
      =/  m  (~(gut by inn.st) c ~)           bgTgGut
      =.  m  ?~  ks=(~(get by new) c)  (~(del by m) cur)  (~(put by m) cur u.ks)
                                              bgTgUpd
      =.  inn.st  (~(put by inn.st) c m)      bgTgInn
      ?:  =(c root)  [changed st]
      =?  fix.st  (jetted c)  (~(put in fix.st) c)   bgTgFix
      =/  bake=sock                           bgTgBake
        ?:  |(frozen (~(has in fix.st) c))  less.c   bgTgHasFix
        =/  ks  (zing ~(val by m))            bgTgKs
        ?~  ks  (norm-sock less.c)            bgTgFloor
        =/  meet  (roll t.ks |=(.. (purr:so k acc)))   bgTgMeet, its gate bgMeetGB
        =/  both  (norm-sock (uni-sock less.c meet))   bgTgBoth
        ?.  (huge:so less.c both)  (norm-sock less.c)  both    bgTgGuard
      =/  old  (~(get by bak.st) c)           bgTgOld
      =^  bake  grew.st  ..                   bgTgRebake
      ?:  =(`bake old)  [changed st]
      [[c changed] st(bak (~(put by bak.st) c bake))]   bgTgPut
    =/  fresh  (skip changed ~(has in qs))    bgFresh
    work(q (weld rest fresh), qs (~(gas in qs) fresh))   bgTail: bgWeld, bgGas

    +norm-sock                                nmArm, its battery nmBat
    +uni-sock                                 usArm, its battery usBat
    +know                                     kwArm, its battery kwBat, the trap kwTrap:
      the dispatch `?-  nomm`, one part per case: kwCons, kwN0 .. kwN7, kwN10,
      kwN11 (kwN11s the static hint, kwN11d the dynamic one), kwN12, kwMean
      inside the cases: kwN0Fold (the end of `%0`, `prod` pushed), kwN6Gen (the
      `%6` whose condition is not known), kwN10Lit / kwN10Rest / kwN10Mole / kwMoleTrap
      (the `lit=(unit)` of `%10`, the rest, the slam of `+mole`, its trap), kwHfS /
      kwHfD (the test `?=(hint-free ..)` of the two `%11`: `hfF` at the tag's axis)
    the touched gate: bgTgRest is what follows `fix.st` (bgTgBake, bgTgOld,
      bgTgRebake, bgTgPut); bgTouchBunt and bgMeetBunt are the bunts of the
      samples of the touched gate and of the meet gate
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

CAP = 10 ** 6
_sz = {}


def size(n):
    """the number of cells of a noun, capped at CAP (`nouns.cells` does not end on the print's
    trap: it expands the shared types)"""
    if n[0] == 'A':
        return 0
    if n[0] == 'R':
        if n[1] not in _sz:
            _sz[n[1]] = CAP
            _sz[n[1]] = size(get(n[1]))
        return _sz[n[1]]
    a = size(n[1])
    return CAP if a >= CAP else min(CAP, 1 + a + size(n[2]))


K = Cut()
root, cut, gate = K.root, K.cut, K.gate


def same(n, path):
    """the part `n` is the arm at Hoon path `path` (an inner core's battery)"""
    if not eqn(n, arm(path)):
        raise AssertionError('%s: not the cut part (the arm changed?)' % path)


P = 's8/bake-graph'
W = P + '/$/^2/$'
gt = lambda b: (8, (1, '*'), (1, b), 0, 1)                 # a gate `[8 [1 bunt] [1 bat] 0 1]`
call = lambda f, sam: (8, f, 9, 2, 10, (6, sam), 0, 2)     # a slam
arm9 = lambda path: (9, cax(path), 0, '*')                 # an arm of `ana` pulled
so = lambda a: (7, (9, '*', 0, '*'), 9, cax('s10/so/' + a), 0, 1)
edit = lambda ax, f: (10, (ax, f), 0, 1)

ba = root('bgArm', P, 'the arm `+bake-graph`: its gate under `~%`')
G = cut('bgArm', ba, (7, gt('bgBat'), 11, '*', 0, 1), [('bgBat', 'the battery of the gate')], 'bgArm')
same(G['bgBat'], P + '/$')
B = cut('bgBat', G['bgBat'],
        (7, (0, 1), 8, gt('bgPickBat'), 8, gt('bgIdcBat'), 8, (1, 1), 8, (1, 0, 0, 0, 0, 0, 0),
         7, edit(4, 'bgBak0'), 7, edit(10, 'bgFix0'), 8, ((0, '*'), 1, 0), 8, ((0, '*'), 1, 0, 0),
         8, (1, 'bgWork'), 9, 2, 0, 1),
        [('bgPickBat', 'the battery of the gate `pick`'), ('bgIdcBat', 'the battery of the gate `idc`'),
         ('bgBak0', '`(~(put by bak.st) root less.root)`'), ('bgFix0', '`(~(put in fix.st) root)`'),
         ('bgWork', 'the battery of the worklist `|-`')], 'bgBat')
same(B['bgPickBat'], P + '/$/^0/$')
same(B['bgIdcBat'], P + '/$/^1/$')
same(B['bgWork'], W)

# pick
PK = cut('bgPickBat', B['bgPickBat'],
         (6, 'bgPkFit', (8, 'bgPkDoor', 9, 2, 10, (6, 7, (0, 3), gt('bgPkGB')), 0, 2), 1, 0),
         [('bgPkFit', '`(huge:so less.c k)`'), ('bgPkDoor', '`~(rep in (~(get ju vars) c))`'),
          ('bgPkGB', 'the battery of the gate of the `rep`')], 'bgPickBat')
grab(PK['bgPkFit'], call(so('huge'), ((0, '*'), 0, '*')), 'bgPkFit')
cut('bgPkDoor', PK['bgPkDoor'], (8, (9, '*', 0, '*'), 9, '*', 10, (6, 'bgPkGet'), 0, 2),
    [('bgPkGet', '`(~(get ju vars) c)`')], 'bgPkDoor')
same(PK['bgPkGB'], P + '/$/^0/$/^0/$')
PG = cut('bgPkGB', PK['bgPkGB'],
         (6, 'bgPgFit', (6, (5, (1, 0), 0, 13), ((1, 0), 0, 12), 6, 'bgPgMore', ((1, 0), 0, 12), 0, 13), 0, 13),
         [('bgPgFit', '`(huge:so less.v k)`'), ('bgPgMore', '`(huge:so less.u.best less.v)`')], 'bgPkGB')
grab(PG['bgPgFit'], call(so('huge'), ((0, '*'), 0, '*')), 'bgPgFit')
grab(PG['bgPgMore'], call(so('huge'), ((0, '*'), 0, '*')), 'bgPgMore')

# the worklist: the end (the print, the final pass) and the step
WK = cut('bgWork', B['bgWork'], (7, (0, 1), 6, (5, (1, 0), 0, '*'), 'bgEnd', 'bgStep'),
         [('bgEnd', 'the end `?~ q`: the print and the final pass'), ('bgStep', 'one evaluation of the worklist')],
         'bgWork')
PR = grab(WK['bgEnd'], (8, (8, (0, 'X'), 9, 2, 10, (6, (7, (0, 3), 1, 'n'), 7, (0, 3), (1, 't'), 0, 1), 0, 2),
                        9, 2, 10, (6, 'g'), 0, 2), 'bgEnd')
same(PR['t'][0], W + '/^0/$')
K.parts.append(('bgPrTrap', 'bgEnd', PR['t'][1], PR['t'][0], 'the trap of the print (`sell !>`), never run'))
K.parts.append(('bgFin', 'bgEnd', PR['g'][1], PR['g'][0], 'the final pass: `res` and the `~(rep by bak.st)`'))
FN = cut('bgFin', PR['g'][0],
         (7, (0, 3), 8, gt('bgResBat'), 8, 'bgFinDoor', 9, 2, 10, (6, 7, (0, 3), 8, 'bgFinBunt', (1, 'bgFinGB'), 0, 1), 0, 2),
         [('bgResBat', 'the battery of the gate `res` of the final pass'), ('bgFinDoor', '`~(rep by bak.st)`'),
          ('bgFinBunt', 'the bunt of the sample of the final gate'), ('bgFinGB', 'the battery of the final gate')],
         'bgFin')
same(FN['bgResBat'], W + '/^1/$')
same(FN['bgFinGB'], W + '/^3/$')
FB = cut('bgFinBunt', FN['bgFinBunt'],
         (('*', '*'), (7, call((9, '*', 0, '*'), ((7, (0, 3), 9, '*', 0, '*'), 7, (0, 3), 8, (1, '*'), (1, 'bgVarMold'), 0, 1)),
                       9, 2, 0, 1), 0, '*'),
         [('bgVarMold', 'the battery of the mold `[=nomm calls=(set bell) seek=cape]`')], 'bgFinBunt')
same(FB['bgVarMold'], W + '/^2/$')
FG = cut('bgFinGB', FN['bgFinGB'],
         (8, 'bgFgNeed', 8, 'bgFgKnow', 8, ((0, '*'), 0, '*'), 'bgFgOut', 'bgFgVars'),
         [('bgFgNeed', '`(need (dat t))`'), ('bgFgKnow', '`(know nomm.d s dat res)`'),
          ('bgFgOut', '`(~(put by out) v [nomm (silt (turn sites ..)) seek.d])`'),
          ('bgFgVars', '`(~(put ju vars) t v)`')], 'bgFinGB')
grab(FG['bgFgKnow'], call(arm9('s8/know'), ((0, '*'), (0, '*'), (0, '*'), 0, '*')), 'bgFgKnow')
FO = cut('bgFgOut', FG['bgFgOut'],
         call((8, (9, '*', 0, '*'), 9, '*', 10, (6, 0, '*'), 0, 2),
              ((0, 6), 7, (0, 3), (0, '*'),
               call((9, '*', 0, '*'), (7, (0, 3), call((9, '*', 0, '*'), ((0, '*'), 7, (0, 3), gt('bgFgTurnGB'))))),
               0, '*')),
         [('bgFgTurnGB', 'the battery of the gate `|=(site (res b k))` of the `turn` over the sites')], 'bgFgOut')
grab(FO['bgFgTurnGB'], call((0, '*'), ((0, 28), 0, 29)), 'bgFgTurnGB')

ST = cut('bgStep', WK['bgStep'],
         (8, (0, '*'), 8, (0, '*'), 7, edit('*', 'bgDelQs'), 8, (7, 'bgSites', 0, 3), 7, edit('*', (4, 0, '*')),
          8, 'bgNewRoll', 8, 'bgKey', 8, 'bgPrev', 7, edit('*', 'bgOutPut'), 8, 'bgTouched',
          7, (0, 1), 8, (7, (0, 1), 'bgTouchRoll'), 'bgTail'),
         [('bgDelQs', '`(~(del in qs) cur)`'),
          ('bgSites', '`(know nomm:(need (dat cur)) (~(got by bak.st) cur) dat idc)`'),
          ('bgNewRoll', 'the `roll` over the sites'), ('bgKey', '`~(key by new)`'),
          ('bgPrev', '`(~(gut by out.st) cur ~)`'), ('bgOutPut', '`(~(put by out.st) cur new-bells)`'),
          ('bgTouched', '`(~(uni in prev) new-bells)`'), ('bgTouchRoll', 'the `roll` over the touched callees'),
          ('bgTail', 'the tail: `fresh`, and `work` again')], 'bgStep')
grab(ST['bgSites'], call(arm9('s8/know'), ('*', '*', (0, '*'), 0, '*')), 'bgSites')
NR = cut('bgNewRoll', ST['bgNewRoll'], call((9, '*', 0, '*'), ((0, 6), 7, (0, 3), gt('bgNewGB'))),
         [('bgNewGB', 'the battery of the gate of the `roll` over the sites')], 'bgNewRoll')
same(NR['bgNewGB'], W + '/^4/$')
TR = cut('bgTouchRoll', ST['bgTouchRoll'],
         call((9, '*', 0, '*'), ('bgTap', 7, (0, 3), 8, 'bgTouchBunt', (1, 'bgTouchGB'), 0, 1)),
         [('bgTap', '`~(tap in touched)`'),
          ('bgTouchBunt', 'the bunt of the sample of the touched gate: `*bell`, `*(list bell)`, `st`'),
          ('bgTouchGB', 'the battery of the gate of the `roll` over the touched callees')],
         'bgTouchRoll')
TG = cut('bgTouchGB', TR['bgTouchGB'],
         (8, 'bgTgGut', 7, edit(2, 'bgTgUpd'), 7, edit('*', 'bgTgInn'),
          6, (5, (0, '*'), 0, '*'), ((0, '*'), 0, '*'), 7, edit('*', 'bgTgFix'), 'bgTgRest'),
         [('bgTgGut', '`(~(gut by inn.st) c ~)`'), ('bgTgUpd', 'the new `m`: `cur` dropped or put'),
          ('bgTgInn', '`(~(put by inn.st) c m)`'), ('bgTgFix', '`=? fix.st (jetted c) (~(put in fix.st) c)`'),
          ('bgTgRest', 'the rest of the touched gate: the bake of `c`, against the old one, kept if it changed')],
         'bgTouchGB')
TG.update(cut('bgTgRest', TG['bgTgRest'],
              (8, 'bgTgBake', 8, 'bgTgOld',
               7, (0, 1), 8, (7, (0, 1), 'bgTgRebake'), 7, edit('*', (0, 5)), 7, ((0, 4), 0, 3),
               6, (5, ((1, 0), 0, 2), 0, 6), ((0, '*'), 0, '*'), ((0, '*'), 0, '*'), 10, (2, 'bgTgPut'), 0, '*'),
              [('bgTgBake', 'the bake of `c`'), ('bgTgOld', '`(~(get by bak.st) c)`'),
               ('bgTgRebake', 'the bake against the old one, with `grew.st`'),
               ('bgTgPut', '`(~(put by bak.st) c bake)`')], 'bgTgRest'))
BK = cut('bgTgBake', TG['bgTgBake'],
         (6, (6, (0, '*'), (1, 0), 6, 'bgTgHasFix', (1, 0), 1, 1), (0, '*'),
          8, 'bgTgKs', 6, (5, (1, 0), 0, 2), 'bgTgFloor', 8, 'bgTgMeet', 8, 'bgTgBoth', 6, 'bgTgGuard', (0, 2), '*'),
         [('bgTgHasFix', '`(~(has in fix.st) c)`'), ('bgTgKs', '`(zing ~(val by m))`'),
          ('bgTgFloor', '`(norm-sock less.c)`'), ('bgTgMeet', 'the `roll` of `purr:so` over `t.ks`'),
          ('bgTgBoth', '`(norm-sock (uni-sock less.c meet))`'), ('bgTgGuard', '`(huge:so less.c both)`')], 'bgTgBake')
grab(BK['bgTgFloor'], call(arm9('s8/norm-sock'), (0, '*')), 'bgTgFloor')
grab(BK['bgTgBoth'], call(arm9('s8/norm-sock'), (7, (0, 3), call(arm9('s8/uni-sock'), ((0, '*'), 0, '*')))), 'bgTgBoth')
grab(BK['bgTgGuard'], call(so('huge'), ((0, '*'), 0, '*')), 'bgTgGuard')
MT = cut('bgTgMeet', BK['bgTgMeet'],
         call((9, '*', 0, '*'), ((0, '*'), 7, (0, 3), 8, 'bgMeetBunt', (1, 'bgMeetGB'), 0, 1)),
         [('bgMeetBunt', 'the bunt of the sample of the meet gate: `*sock`, `i.ks`'),
          ('bgMeetGB', 'the battery of the gate `|=([k=sock acc=_i.ks] (purr:so k acc))`')], 'bgTgMeet')
grab(MT['bgMeetGB'], call(so('purr'), ((0, 28), 0, 29)), 'bgMeetGB')
cut('bgTail', ST['bgTail'],
    (7, edit('*', (0, 5)), 7, ((0, 4), 0, 3), 8, 'bgFresh', 9, 2, 10, ('*', 'bgWeld'), 10, (6, 'bgGas'), 0, '*'),
    [('bgFresh', '`(skip changed ~(has in qs))`'), ('bgWeld', '`(weld rest fresh)`'),
     ('bgGas', '`(~(gas in qs) fresh)`')], 'bgTail')

# +norm-sock, +uni-sock, +know
na = root('nmArm', 's8/norm-sock', 'the arm `+norm-sock`: its gate under `~%`')
N = cut('nmArm', na, (7, gt('nmBat'), 11, '*', 0, 1), [('nmBat', 'the battery of `+norm-sock`')], 'nmArm')
same(N['nmBat'], 's8/norm-sock/$')
ua = root('usArm', 's8/uni-sock', 'the arm `+uni-sock`: its gate under `~%`')
U = cut('usArm', ua, (7, gt('usBat'), 11, '*', 0, 1), [('usBat', 'the battery of `+uni-sock`')], 'usArm')
same(U['usBat'], 's8/uni-sock/$')
ka = root('kwArm', 's8/know', 'the arm `+know`: its gate under `~%`')
KN = cut('kwArm', ka, (7, gt('kwBat'), 11, '*', 0, 1), [('kwBat', 'the battery of `+know`')], 'kwArm')
same(KN['kwBat'], 's8/know/$')
KB = cut('kwBat', KN['kwBat'], (8, (1, 0), 8, ((0, '*'), 1, 1), 8, (1, 0), 7, (0, 1), 8, (1, 'kwTrap'), '*'),
         [('kwTrap', 'the battery of the trap of `+know` (its `loop`)')], 'kwBat')
same(KB['kwTrap'], 's8/know/$/^0/$')
# the trap of `+know`: the dispatch on the nomm (`nomm` is axis 252 of the trap's subject
# `[trap fold sub gen gate]`), one part per case, in the order of the `?-`
kwc = lambda t: (6, (3, 0, 252), (5, (1, t), 0, 504), 1, 1)
KWN = [('kwN0', 0), ('kwN1', 1), ('kwN2', 2), ('kwN3', 3), ('kwN4', 4), ('kwN5', 5), ('kwN6', 6), ('kwN7', 7),
       ('kwN10', 10), ('kwN11', 11), ('kwN12', 12)]
shape = 'kwMean'
for nm, t in reversed(KWN):
    shape = (6, kwc(t), nm, shape)
KT = cut('kwTrap', KB['kwTrap'], (7, (0, 1), 7, (0, 1), 6, (6, (3, 0, 252), (3, 0, 504), 1, 1), 'kwCons', shape),
         [('kwCons', 'the case `[^ *]` of `+know`')]
         + [(nm, 'the case `[%%%d *]` of `+know`' % t) for nm, t in KWN]
         + [('kwMean', 'the case `[%mean *]` of `+know`')], 'kwTrap')
K11 = cut('kwN11', KT['kwN11'], (6, (6, (3, 0, 1010), (1, 1), 1, 0), 'kwN11s', 'kwN11d'),
          [('kwN11s', 'the case `[%11 @ *]` of `+know`: a static hint'),
           ('kwN11d', 'the case `[%11 ^ *]` of `+know`: a dynamic hint')], 'kwN11')
# the test `?=(hint-free ..)` of the two `%11` cases: the same chain on the tag's axis
hfc = lambda t: (5, (1, cord(t)), 0, 'x')
hf = (6, (6, hfc('hunk'), (1, 0), 6, hfc('hand'), (1, 0), 6, hfc('mean'), (1, 0), 6, hfc('lose'), (1, 0), hfc('spot')),
      (1, 0), 6, hfc('fast'), (1, 0), hfc('memo'))
rec = (8, '*', 7, '*', 7, '*')
HS = cut('kwN11s', K11['kwN11s'], (7, (0, 1)) + rec + (6, (6, (0, 14), (6, 'kwHfS', '*', 1, 1), 1, 1), '*', '*'),
         [('kwHfS', 'the test `?=(hint-free p.nomm)` of a static hint')], 'kwN11s')
HD = cut('kwN11d', K11['kwN11d'],
         (7, (0, 1)) + rec + (7, (0, 1)) + rec + (6, (6, (0, 30), (6, 'kwHfD', '*', 1, 1), 1, 1), '*', '*'),
         [('kwHfD', 'the test `?=(hint-free p.p.nomm)` of a dynamic hint')], 'kwN11d')
HFAX = {'kwHfS': norm(grab(HS['kwHfS'], hf, 'kwHfS')['x'][0])[1], 'kwHfD': norm(grab(HD['kwHfD'], hf, 'kwHfD')['x'][0])[1]}
cut('kwN0', KT['kwN0'], (6, (5, (1, 0), 0, 505), '*', 8, '*', 'kwN0Fold'),
    [('kwN0Fold', 'the end of the case `[%0 *]`, with `prod` pushed: the read of a fully known part is a literal')],
    'kwN0')
cut('kwN6', KT['kwN6'], (7, (0, 1)) + rec + (6, '*', '*', 'kwN6Gen'),
    [('kwN6Gen', 'the case `[%6 *]` when the condition is not known: both branches and `+double-int`')], 'kwN6')
ML = cut('kwN10', KT['kwN10'], (7, (0, 1)) + rec + (7, (0, 1)) + rec + (8, 'kwN10Lit', 'kwN10Rest'),
         [('kwN10Lit', 'the `lit=(unit)` of the case `[%10 *]`: the edit of two literals, by `+mole`'),
          ('kwN10Rest', 'the end of the case `[%10 *]`, with `lit` pushed')], 'kwN10')
ML.update(cut('kwN10Lit', ML['kwN10Lit'], (6, '*', 'kwN10Mole', 1, 0),
              [('kwN10Mole', 'the `(mole |.(..))` of the case `[%10 *]`: `+mole` of layer 4 slammed on the trap')],
              'kwN10Lit'))
ML.update(cut('kwN10Mole', ML['kwN10Mole'],
              (8, (9, cax('s13/mole'), 0, '*'), 9, 2, 10, (6, 7, (0, 3), (1, 'kwMoleTrap'), 0, 1), 0, 2),
              [('kwMoleTrap', 'the battery of the trap `|.(.*([don rec] [%10 [ax %0 2] %0 3]))` of the `+mole`')],
              'kwN10Mole'))
same(ML['kwMoleTrap'], 's8/know/$/^0/$/^0/$')

# `+val:by`
va = root('bvArm', 's15/by/val', 'the arm `+val:by`: its trap, run')
BV = cut('bvArm', va, (8, (1, 0), 8, (1, 'bvLoop'), 9, 2, 0, 1), [('bvLoop', 'the battery of the trap of `+val:by`')],
         'bvArm')
same(BV['bvLoop'], 's15/by/val/^0/$')

# the mold `(map key value)` (layer 2) and what its bunt runs: the builders `tree` and `pair`
# of layer 1 (the bunt of the sample of the final gate runs `$:(map bell MOLD)`)
gb_ = lambda nm: (8, '*', (1, nm), 0, 1)                   # a mold builder under its default molds
ma = root('mapArm', 's15/map', 'the arm `+map`: its builder under the default molds')
MP = cut('mapArm', ma, gb_('mapBuilder'), [('mapBuilder', 'the battery of the builder of `+map`')], 'mapArm')
same(MP['mapBuilder'], 's15/map/$')
MB = cut('mapBuilder', MP['mapBuilder'], gt('mapMold'), [('mapMold', 'the battery of the mold `(map key value)`')],
         'mapBuilder')
same(MB['mapMold'], 's15/map/$/^0/$')
ta = root('treeArm', 's16/tree', 'the arm `+tree`: its builder under the default mold')
TA = cut('treeArm', ta, gb_('treeBuilder'), [('treeBuilder', 'the battery of the builder of `+tree`')], 'treeArm')
same(TA['treeBuilder'], 's16/tree/$')
cut('treeBuilder', TA['treeBuilder'], gt('treeMold'), [('treeMold', 'the battery of the mold `(tree node)`')],
    'treeBuilder')
pa = root('pairArm', 's16/pair', 'the arm `+pair`: its builder under the default molds')
PA = cut('pairArm', pa, gb_('pairBuilder'), [('pairBuilder', 'the battery of the builder of `+pair`')], 'pairArm')
same(PA['pairBuilder'], 's16/pair/$')
cut('pairBuilder', PA['pairBuilder'], (8, ((0, 50), 0, 54), (1, 'pairMold'), 0, 1),
    [('pairMold', 'the battery of the mold `(pair p q)`')], 'pairBuilder')

# Lean text, as `cut_text` writes it; the end of the worklist as the print `psF` (its trap is
# kept whole, with no equation), cell counts capped
HUGE = {'bgArm', 'bgBat', 'bgWork', 'bgEnd', 'bgPrTrap'}
N_ = {r[0]: r[2] for r in K.roots if r[4]}
N_.update({p[0]: p[3] for p in K.parts})
par = {p[0]: p[1] for p in K.parts}
kids = lambda nm: [(k, N_[k]) for k in N_ if par.get(k) == nm]


def count(nm, n):
    c = size(n)
    assert (c >= CAP) == (nm in HUGE), nm
    return 'more than 10^6 cells (it holds the print\'s trap)' if c >= CAP else '%d cells' % c


lines = []
for nm, ex, n, doc, _ in K.roots:
    lines.append('/-- %s, %s. -/\ndef %s : Noun := %s' % (doc, count(nm, n), nm, ex))
for nm, pa, ax, n, doc in K.parts:
    lines.append('/-- %s, %s: axis `%d` of `%s`. -/\ndef %s : Noun := (slot? %d %s).getD (A 0)'
                 % (doc, count(nm, n), ax, pa, nm, ax, pa))
lines.append('')
for nm in N_:
    if nm in ('bgEnd', 'bgPrTrap'):
        continue
    lines.append('theorem %s_eq : %s = %s := by kernel_rfl' % (nm, nm, lean(N_[nm], kids(nm))))
for nm in ('kwHfS', 'kwHfD'):
    lines.append('theorem %s_ax : %s = hfF %d := by kernel_rfl' % (nm, nm, HFAX[nm]))
lines.append('theorem bgEnd_eq : bgEnd = psF %d %d bgPrTrap bgFin := by kernel_rfl'
             % (norm(PR['X'][0])[1], norm(PR['n'][0])[1]))
for nm, path in [('bgArm', P), ('nmArm', 's8/norm-sock'), ('usArm', 's8/uni-sock'), ('kwArm', 's8/know')]:
    lines.append('theorem ana_%s : slot? %s ana = some %s := by kernel_rfl' % (nm, lax(path), nm))
for nm, path, core in [('mapArm', 's15/map', 'layer2'), ('treeArm', 's16/tree', 'layer1'),
                       ('pairArm', 's16/pair', 'layer1')]:
    lines.append('theorem %s_%s : slot? %s %s = some %s := by kernel_rfl' % (core, nm, lax(path), core, nm))
sys.stdout.write('\n'.join(lines) + '\n')
