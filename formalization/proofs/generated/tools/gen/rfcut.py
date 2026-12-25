"""The cut of the pill's `+register-fast` (`s8/register-fast`) into named parts,
proofs/generated/ArmParts/RegisterFastCut.lean.  Every part is found by matching the arm
against its shape (`grab`), so a moved or changed arm fails here.  The twelve
prints `%-  (print-ska n |.(..))  gen` are parts written as `psF X n t g`
(`proofs/Link/Analysis/SkaCallgraph.lean`: the gate `print-ska` at axis `X`, the
trap `t` never run, `g` the formula of `gen`), so `ps_run` runs every one of
them; the two loops are the traps `rfL1` (`past-loop`) and `rfL2`
(`sock-loop`).  Prints the Lean text that goes between `-- BEGIN gen rfcut`
and `-- END gen rfcut`.

    python3 proofs/generated/tools/gen/rfcut.py

Run it under a memory cap, for example `proofs/generated/tools/capped.sh 4G`.

    |=  [clue=sock prod=sock reg=regs]          rfArm, its battery rfBat
    =/  gen  [miss=| reg]
    ?:  |(?=(%void clue) ?=(%void prod))  gen
    ?.  (all:ca cape.clue)  (print)  gen         rfAllClue, rfPrLostClue
    =/  clue=*  data.clue
    ?.  ?=([name=$@(@tas [@tas @]) dad=^ *] clue)  (print)  gen
                                                rfClueT, rfPrBadClue
    =/  label=term  ?@(name.clue name.clue (cat 3 -.name.clue (scot %ud +.name.clue)))
                                                rfLabel
    ?.  ((sane %tas) label)  (print)  gen       rfSane, rfPrInsane
    ?~  parent=(fast-parent dad.clue)  (print)  gen
                                                rfParent, rfPrParent
    ?~  u.parent  (the root registration)       rfRoot: rfAllProd, rfPrLostRoot,
                                                rfRtRoot, rfPrAtomRoot
    (the child registration)                    rfChild: rfAxT, rfPrWeird,
      =/  batt  (pull:so prod 2)  ?.  ..        rfBattF, rfBattT, rfPrLostBatt, rfPrAtomBatt
      =/  fore  (pull:so prod axis)  ?>  ?=(^ fore)
                                                rfFore
      =/  past=(list path)  ..                  rfPast
      |-  (past-loop)                           rfL1: rfPrMissParent, rfSocks
        |-  (sock-loop)                         rfL2: rfPrMissPath, rfHuge, rfDarn,
                                                rfPrMatched (its gen rfRtChild)

    +fast-parent, +safe                         fpArm, fpBat; sfeArm, sfeBat (in `ana`:
                                                ana_fpArm, ana_sfeArm)
    +sane (layer 4)                             snaArm, snaBat, snaIn: snaEnd, snaMet, the loops
                                                snaTas, snaTa, snaUtf
    +scot (layer 4), for the label              scotArm, scotBat (scot_at); layer 4 in `ana`
                                                (ana_layer4)
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

VOID = cord('void')
roots, parts, prints = [], [], []


def cut(parent, pn, shape, docs, what):
    """the parts of `parent` (noun `pn`) that `shape` names, in the order of `docs`"""
    g = grab(pn, shape, what)
    for nm, doc in docs:
        n, ax = g[nm]
        parts.append((nm, parent, ax, n, doc))
    return {k: v[0] for k, v in g.items()}


def pr(parent, nm, pn, doc):
    """a print `[8 [8 [0 X] 9 2 10 [6 [7 [0 3] 1 n] 7 [0 3] [1 t] 0 1] 0 2] 9 2 10 [6 g] 0 2]`,
    its trap `t` cut out (kept whole: it quotes types) as `nm` with `Tr` for `Pr`"""
    g = grab(pn, (8, (8, (0, 'X'), 9, 2, 10, (6, (7, (0, 3), 1, 'n'), 7, (0, 3), (1, 't'), 0, 1), 0, 2),
                  9, 2, 10, (6, 'g'), 0, 2), nm)
    tn = nm.replace('rfPr', 'rfTr')
    parts.append((tn, nm, g['t'][1], g['t'][0], 'the trap of `%s`' % nm))
    prints.append((nm, g['X'][0], g['n'][0], tn, g['g'][0], doc))


ra = arm('s8/register-fast')
roots.append(('rfArm', 'armtab.«s8/register-fast».arm', ra, 'the arm `+register-fast`: its gate'))
G = cut('rfArm', ra, (7, (8, (1, '*'), (1, 'rfBat'), 0, 1), 11, '*', 0, 1),
        [('rfBat', 'the battery of the gate')], 'rfArm')
PR = (8, (8, (0, '*'), 9, 2, 10, (6, (7, (0, 3), 1, '*'), 7, (0, 3), (1, '*'), 0, 1), 0, 2), 9, 2, 10, (6, '*'), 0, 2)
B = cut('rfBat', G['rfBat'],
        (8, ((1, 1), 0, 27),
         6, (6, (5, (1, VOID), 0, 28), (1, 0), 6, (5, (1, VOID), 0, 58), (1, 0), 1, 1), (0, 2),
         6, 'rfAllClue',
         (8, (0, 57), 6, 'rfClueT',
          (8, 'rfLabel', 6, 'rfSane',
           (8, 'rfParent', 6, (5, (1, 0), 0, 2), 'rfPrParent', 6, (5, (1, 0), 0, 5), 'rfRoot', 'rfChild'),
           'rfPrInsane'),
          'rfPrBadClue'),
         'rfPrLostClue'),
        [('rfAllClue', '`(all:ca cape.clue)`'), ('rfClueT', '`?=([name=$@(@tas [@tas @]) dad=^ *] clue)`'),
         ('rfLabel', 'the label: `name.clue`, or `(cat 3 -.name.clue (scot %ud +.name.clue))`'),
         ('rfSane', '`((sane %tas) label)`'), ('rfParent', '`(fast-parent dad.clue)`'),
         ('rfRoot', 'the root registration'), ('rfChild', 'the child registration'),
         ('rfPrParent', 'the print `fast-bad-clue-parent`'), ('rfPrInsane', 'the print `fast-insane-label`'),
         ('rfPrBadClue', 'the print `fast-bad-clue`'), ('rfPrLostClue', 'the print `fast-lost-clue`')], 'rfBat')
R = cut('rfRoot', B['rfRoot'],
        (6, 'rfAllProd', (6, (6, (3, 0, 1013), (3, 0, 2026), 1, 1), ((0, 60), 'rfRtRoot'), 'rfPrAtomRoot'),
         'rfPrLostRoot'),
        [('rfAllProd', '`(all:ca cape.prod)`'),
         ('rfRtRoot', '`(register-template ~[label] prod clue +.gen)`'),
         ('rfPrAtomRoot', 'the print `fast-atom-root`'), ('rfPrLostRoot', 'the print `fast-lost-root`')], 'rfRoot')
K = cut('rfChild', B['rfChild'],
        (8, (0, 11), 6, 'rfAxT',
         (8, 'rfBattF', 6, 'rfBattT',
          (6, (3, 0, 5), (8, 'rfFore', 6, (3, 0, 2), (8, 'rfPast', 8, (1, 'rfL1'), 9, 2, 0, 1), 0, 0),
           'rfPrAtomBatt'),
          'rfPrLostBatt'),
         'rfPrWeird'),
        [('rfAxT', '`&((gth axis 1) =(3 (cap axis)))`'), ('rfBattF', '`(pull:so prod 2)`'),
         ('rfBattT', '`&(?=(^ batt) (all:ca cape.batt))`'), ('rfFore', '`(pull:so prod axis)`'),
         ('rfPast', '`past`: `+tap:in` of the parents found in `root` and `batt`'),
         ('rfL1', 'the battery of `past-loop`'),
         ('rfPrAtomBatt', 'the print `fast-atom-batt`'), ('rfPrLostBatt', 'the print `fast-lost-batt`'),
         ('rfPrWeird', 'the print `fast-weird-axis`')], 'rfChild')
# `past`: `~(tap in (~(uni in A) B))`, the two sets cut out: A of `root`, B of `batt`, both on the
# subject `[fore batt axis ..]`
cut('rfPast', K['rfPast'],
    (8, '*', 9, '*', (10, (6, 7, (0, 3), 8, (8, '*', 9, '*', (10, (6, 7, (0, 3), 'rfPastA'), 0, 2)),
                       9, 2, 10, (6, 7, (0, 3), 'rfPastB'), 0, 2), 0, 2)),
    [('rfPastA', '`?.  (~(has by root.gen) data.fore)  ~  ?.  (all:ca cape.fore)  ~  (~(get ju root.gen) data.fore)`'),
     ('rfPastB', 'the parents in `batt.gen`: `(~(get ju batt.gen) data.batt-fore)` of `(pull:so fore 2)`')],
    'rfPast')
L1 = cut('rfL1', K['rfL1'],
         (7, (0, 1), 6, (5, (1, 0), 0, 6), 'rfPrMissParent', 8, ((0, 254), 0, 12), 8, 'rfSocks',
          8, (1, 'rfL2'), 9, 2, 0, 1),
         [('rfPrMissParent', 'the print `missed-parent`, on `gen(miss &)`'),
          ('rfSocks', '`socks`: `+tap:in` of the socks of `core` at the parent path'),
          ('rfL2', 'the battery of `sock-loop`')], 'rfL1')
L2 = cut('rfL2', L1['rfL2'],
         (7, (0, 1), 6, (5, (1, 0), 0, 6), 'rfPrMissPath', 6, 'rfHuge', (8, 'rfDarn', 'rfPrMatched'),
          9, 2, 10, (6, 0, 13), 0, 1),
         [('rfPrMissPath', 'the print `missed-path`, on `past-loop(past t.past)`'),
          ('rfHuge', '`(huge:so i.socks fore)`'),
          ('rfDarn', '`(darn:so [[& |] data.batt ~] axis i.socks)`'),
          ('rfPrMatched', 'the print `matched`, on `[miss.gen (register-template pax template clue +.gen)]`')],
         'rfL2')
for nm, parent, src in [('rfPrLostClue', 'rfBat', B), ('rfPrBadClue', 'rfBat', B), ('rfPrInsane', 'rfBat', B),
                        ('rfPrParent', 'rfBat', B), ('rfPrLostRoot', 'rfRoot', R), ('rfPrAtomRoot', 'rfRoot', R),
                        ('rfPrWeird', 'rfChild', K), ('rfPrLostBatt', 'rfChild', K),
                        ('rfPrAtomBatt', 'rfChild', K), ('rfPrMissParent', 'rfL1', L1),
                        ('rfPrMissPath', 'rfL2', L2), ('rfPrMatched', 'rfL2', L2)]:
    pr(parent, nm, src[nm], '')
# the gen of `matched`: `[7 [0 3] [0 32764] RT]`, the call of +register-template cut out
gm = [p for p in prints if p[0] == 'rfPrMatched'][0][4]
g = grab(gm, (7, (0, 3), (0, '*'), 'rfRtChild'), 'rfPrMatched gen')
parts.append(('rfRtChild', 'rfPrMatched', None, g['rfRtChild'][0],
              '`(register-template pax template clue +.gen)` in `rfPrMatched`'))

# the arms the gate calls that no file has cut: +fast-parent and +safe (gates of `ana`)
for nm, path, a, doc in [('fp', 's8/fast-parent', arm('s8/fast-parent'), '`fast-parent`'),
                         ('sfe', 's8/safe', arm('s8/safe'), '`safe`')]:
    roots.append((nm + 'Arm', 'armtab.«%s».arm' % path, a, 'the arm %s: its gate' % doc))
    cut(nm + 'Arm', a, (8, (1, 0, 0), (1, nm + 'Bat'), 0, 1), [(nm + 'Bat', 'the battery of %s' % doc)], path)
# +sane of layer 4: the gate on `a`, the gate on `b` (snaIn), and its three loops
sa = arm('s13/sane')
roots.append(('snaArm', 'armtab.«s13/sane».arm', sa, 'the arm `sane` of layer 4: its gate on `a=@ta`'))
cut('snaArm', sa, (8, (1, 0), (1, 'snaBat'), 0, 1), [('snaBat', 'the battery of the gate `sane` on `a`')], 's13/sane')
SB = cut('snaBat', slot(29, sa), (8, (1, 0), (1, 'snaIn'), 0, 1), [('snaIn', 'the battery of the gate on `b=@`')], 'snaBat')
cut('snaIn', SB['snaIn'],
    (6, (5, (1, cord('t')), 'snaEnd'),
     (8, ((1, 0), 'snaMet'), 6, (5, (1, cord('tas')), 0, 62), (8, (1, 'snaTas'), 9, 2, 0, 1),
      6, (5, (1, cord('ta')), 0, 62), (8, (1, 'snaTa'), 9, 2, 0, 1), 8, (1, 'snaUtf'), 9, 2, 0, 1), 1, 0),
    [('snaEnd', '`(end 3 a)`'), ('snaMet', '`(met 3 b)`'), ('snaTas', 'the battery of the loop of `%tas`'),
     ('snaTa', 'the battery of the loop of `%ta`'), ('snaUtf', 'the battery of the loop of other bases')], 'snaIn')
extra = ['theorem ana_%sArm : slot? %s ana = some %sArm := by kernel_rfl' % (nm, lax(path), nm)
         for nm, path in [('fp', 's8/fast-parent'), ('sfe', 's8/safe')]]
# the label `(cat 3 -.name (scot %ud +.name))`: +scot (layer 4), its `rent` of the door `co` is
# `~+  `@ta`(rap 3 rend)` (checked here, run through `coDoorBat`); +rap is `rapBat` of
# proofs/Link/Interpreter/MookTon.lean
sc = arm('s13/scot')
roots.append(('scotArm', 'armtab.«s13/scot».arm', sc, 'the arm `scot` of layer 4: its gate'))
cut('scotArm', sc, (7, (8, (1, '*'), (1, 'scotBat'), 0, 1), 11, '*', 0, 1),
    [('scotBat', 'the battery of `scot` of layer 4')], 's13/scot')
grab(arm('s13/co/rent'), (11, '*', 11, (cord('memo'), 1, 0), '*'), 's13/co/rent')
# the axis of a layer in `ana`, from the axes of the cores in the pill's core
_cores = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pillarms', 'armtab.json')))['cores']
def rel(inner, outer):
    """the axis of the core `inner` in the core `outer` (both spines of the pill's core)"""
    a, b = _cores[inner]['abs'], _cores[outer]['abs']
    k = a.bit_length() - b.bit_length()
    assert a >> k == b, (inner, outer)
    return (1 << k) | (a & ((1 << k) - 1))
extra += ['theorem sane_at : slot? %s layer4 = some snaArm := by kernel_rfl' % lax('s13/sane'),
          'theorem scot_at : slot? %s layer4 = some scotArm := by kernel_rfl' % lax('s13/scot'),
          'theorem ana_layer4 : slot? %d ana = some layer4 := by kernel_rfl' % rel('s13', 's8')]

# Lean text, as `cut_text` writes it, the prints as `psF`
N = {r[0]: r[2] for r in roots}
N.update({p[0]: p[3] for p in parts})
par = {p[0]: p[1] for p in parts}
prn = {p[0] for p in prints}
lines = []
for nm, ex, n, doc in roots:
    lines.append('/-- %s, %d cells. -/\ndef %s : Noun := %s' % (doc, cells(n), nm, ex))
for nm, pa, ax, n, doc in parts:
    if nm == 'rfRtChild':
        lines.append('/-- %s, %d cells. -/\ndef %s : Noun := %s' % (doc, cells(n), nm, lean(n)))
    else:
        lines.append('/-- %s, %d cells: axis `%d` of `%s`. -/\ndef %s : Noun := (slot? %d %s).getD (A 0)'
                     % (doc, cells(n), ax, pa, nm, ax, pa))
lines.append('')
traps = {p[3] for p in prints}
kids = lambda nm: [(k, N[k]) for k in N if par.get(k) == nm and k != 'rfRtChild']
for nm in N:
    if nm in prn or nm in traps or nm == 'rfRtChild':
        continue
    lines.append('theorem %s_eq : %s = %s := by kernel_rfl' % (nm, nm, lean(N[nm], kids(nm))))
for nm, X, n, tn, gn, _ in prints:
    sub = [('rfRtChild', N['rfRtChild'])] if nm == 'rfPrMatched' else []
    lines.append('theorem %s_eq : %s = psF %d %d %s %s := by kernel_rfl'
                 % (nm, nm, norm(X)[1], norm(n)[1], tn, lean(gn, sub)))
lines.append('theorem rfBat_pill : rfBat = register_fast.battery := by kernel_rfl')
lines += extra
sys.stdout.write('\n'.join(lines) + '\n')
