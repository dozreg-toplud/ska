"""The cut of the pill's `+cole-match` (`s8/cole-match`), track P,
lemmas/Compiler/PokeLinkColeMatch.lean.  The three loops are cut out as
batteries (checked against the traps of the arm table), the gates they call
as opaque parts: only the shape of the answer is proved (`~` or `[~ ring]`),
so only the `hed:so`, `tel:so` and `peg` of the formula loop are run.  Every
part is found by matching against its shape (`grab`), so a moved or changed
arm fails here.  Prints the Lean text that goes between `-- BEGIN gen cmcut`
and `-- END gen cmcut`.

    heavy.sh 4G python3 tools/gen/cmcut.py

    |=  [b=bell seek=cape core=(jug path sock) arms=(jug ^ path) hot=(set ring)]
                                              cmArm, its battery cmBat
    ~+
    =/  cands=(set path)  (~(get ju arms) fol.b)
                                              cmGet
    ?:  =(~ cands)  ~
    |-                                        path loop, cmPlBat
    ?~  core  ~
    =;  matching-axe-any=(unit @)            cmAny
      ?^  matching-axe-any  `[p.n.core u.matching-axe-any]
      =/  l  path-loop(core l.core)
      ?^  l  l
      path-loop(core r.core)
    ?.  (~(has in cands) p.n.core)  ~       cmHasC
    =/  templates=(set sock)  q.n.core
    |-                                        template loop, cmTlBat
    ?~  templates  ~
    =;  matching-axe=(unit @)                cmBody
      ?^  matching-axe  matching-axe
      =/  l  template-loop(templates l.templates)
      ?^  l  l
      template-loop(templates r.templates)
    =/  template=sock  n.templates
    ?:  ?&  ?=(^ template)  !=(~ (yea:ca (int:ca seek cape.template)))  ==
                                              cmTmplTest
      ~
    =/  nest=?  (huge:so less.b template)    cmNest
    ?.  |(nest (jibe:so less.b template))  ~
                                              cmJibe
    =/  template-fol=sock  (hed:so template)
                                              cmHed
    =/  axis=@  2
    =;  axe=(unit @)
      ?:  |(nest ?=(~ axe))  axe
      ?:((~(has in hot) [p.n.core u.axe]) axe ~)
                                              cmHot
    |-                                        formula loop, cmFlBat
    ?.  &(?=(^ template-fol) (all:ca cape.template-fol))  ~
                                              cmAll
    ?:  =(data.template-fol fol.b)  `axis
    ?.  ?=([^ *] data.template-fol)  ~
    =/  h  fol-loop(template-fol (hed:so template-fol), axis (peg axis 2))
                                              cmFHed, cmPeg2
    ?^  h  h
    fol-loop(template-fol (tel:so template-fol), axis (peg axis 3))
                                              cmFTel, cmPeg3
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


def same(n, path):
    """the part `n` is the arm at Hoon path `path` (a trap's battery)"""
    if not eqn(n, arm(path)):
        raise AssertionError('%s: not the cut part (the arm changed?)' % path)


P = 's8/cole-match'
ca = arm(P)
roots.append(('cmArm', 'armtab.«%s».arm' % P, ca, 'the arm `+cole-match`: its gate under `~%`'))
G = cut('cmArm', ca, (7, (8, (1, '*'), (1, 'cmBat'), 0, 1), 11, '*', 0, 1),
        [('cmBat', 'the battery of the gate')], 'cmArm')
same(G['cmBat'], P + '/$')
B = cut('cmBat', G['cmBat'], (11, '*', 8, 'cmGet', 6, (5, (1, 0), 0, 2), (1, 0), 8, (1, 'cmPlBat'), 9, 2, 0, 1),
        [('cmGet', '`(~(get ju arms) fol.b)`'), ('cmPlBat', 'the battery of the path loop')], 'cmBat')
same(B['cmPlBat'], P + '/$/^0/$')
# `?^ x` as Nock: `[6 [3 0 2] [1 1] 1 0]`, the test of the branch that recurs
ifat = (6, (3, 0, 2), (1, 1), 1, 0)
rec = lambda ax: (9, 2, 10, ('*', 0, '*'), 0, ax)
L = cut('cmPlBat', B['cmPlBat'],
        (7, (0, 1), 6, (5, (1, 0), 0, '*'), (1, 0),
         8, 'cmAny', 6, ifat, (8, rec(3), 6, ifat, rec(7), 0, 2), (1, 0), (0, '*'), 0, 5),
        [('cmAny', '`matching-axe-any`: the template loop where `(~(has in cands) p.n.core)`')], 'cmPlBat')
L = cut('cmAny', L['cmAny'], (6, 'cmHasC', (8, (0, '*'), 8, (1, 'cmTlBat'), 9, 2, 0, 1), 1, 0),
        [('cmHasC', '`(~(has in cands) p.n.core)`'), ('cmTlBat', 'the battery of the template loop')], 'cmAny')
same(L['cmTlBat'], P + '/$/^0/$/^0/$')
T = cut('cmTlBat', L['cmTlBat'],
        (7, (0, 1), 6, (5, (1, 0), 0, '*'), (1, 0),
         8, (8, (0, '*'), 'cmBody'), 6, ifat, (8, rec(3), 6, ifat, rec(7), 0, 2), 0, 2),
        [('cmBody', '`matching-axe`: the work on the template `n.templates`')], 'cmTlBat')
T = cut('cmBody', T['cmBody'],
        (6, 'cmTmplTest', (1, 0), 8, 'cmNest',
         6, (6, (0, 2), (1, 0), 6, 'cmJibe', (1, 0), 1, 1),
         (8, 'cmHed', 8, (1, 2), 8, (8, (1, 'cmFlBat'), 9, 2, 0, 1),
          6, (6, (0, '*'), (1, 0), 6, (5, (1, 0), 0, 2), (1, 0), 1, 1), (0, 2), 6, 'cmHot', (0, 2), 1, 0),
         1, 0),
        [('cmTmplTest', 'the test `?&(?=(^ template) !=(~ (yea:ca (int:ca seek cape.template))))`'),
         ('cmNest', '`(huge:so less.b template)`'), ('cmJibe', '`(jibe:so less.b template)`'),
         ('cmHed', '`(hed:so template)`'), ('cmFlBat', 'the battery of the formula loop'),
         ('cmHot', '`(~(has in hot) [p.n.core u.axe])`')], 'cmBody')
same(T['cmFlBat'], P + '/$/^0/$/^0/$/^0/$')
edit2 = lambda a, b, ax: (9, 2, 10, ('*', a), 10, ('*', b), 0, ax)
cut('cmFlBat', T['cmFlBat'],
    (7, (0, 1), 6, (6, (3, 0, '*'), (6, 'cmAll', (1, 0), 1, 1), 1, 1),
     (6, (5, (0, '*'), 0, '*'), ((1, 0), 0, '*'), 6, (6, (3, 0, '*'), (3, 0, '*'), 1, 1),
      (8, edit2('cmFHed', 'cmPeg2', 1), 6, ifat, edit2('cmFTel', 'cmPeg3', 3), 0, 2), 1, 0), 1, 0),
    [('cmAll', '`(all:ca cape.template-fol)`'), ('cmFHed', '`(hed:so template-fol)`'),
     ('cmPeg2', '`(peg axis 2)`'), ('cmFTel', '`(tel:so template-fol)`'), ('cmPeg3', '`(peg axis 3)`')],
    'cmFlBat')

text = cut_text(roots, parts)
text += 'theorem ana_cmArm : slot? %s ana = some cmArm := by kernel_rfl\n' % lax(P)
sys.stdout.write(text)
