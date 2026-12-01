"""The cut of the `%dire` branch of the pill's `+poke` (`s2/poke/$`, the last case of its
dispatch; the ovum is validated by `+validate-bell`, `vovum_dire`), and of
`+compiled-nary` (`s3/compiled-nary`), track P, lemmas/Compiler/PokeLinkDire.lean.  Every
part is found by matching the arm against its shape (`grab`), so a moved or changed arm
fails here.  Prints the Lean text that goes between `-- BEGIN gen direcut` and
`-- END gen direcut`.

    heavy.sh 4G python3 tools/gen/direcut.py

    %dire                                    dsB, the branch (a `%toss` hint on the tag)
      =^  scc  sccs.cache.state
        (scc-of b.ovo calls.long-ska.state sccs.cache.state)        dsScc
      =^  straight  cache.state  ~>  %ska
        ?:  mono.ovo  (compiled-mono b.ovo scc)                     dsMono
        (compiled-nary b.ovo scc)                                   dsNary
      =/  out  ~>(%ska (optimize straight))                         dsOpt
      [[%ir b.ovo out ~] ..poke]

    +compiled-nary                           nyArm, the gate nyBat
      ?^  s=(~(get by nary.cache.state) b)  [u.s cache.state]       nyGet, nyHit
      =^  m  cache.state  (compile-scc [scc [code jets calls]:long-ska.state jets-hot.state cache.state])
                                                                    nyMiss: nyCsc, then nyGot
      [(~(got by m) b) cache.state]

    +compile-scc                             cscArm, the gate cscBat (under `%fast`)
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

FAST, JETS, FULL, DIRE = cord('fast'), cord('jets'), cord('full'), cord('dire')
SKA, IR = cord('ska'), cord('ir')
K = Cut()
root, cut, gate = K.root, K.cut, K.gate

# the %dire branch of +poke: the last case of the dispatch, with no test
pb = arm('s2/poke/$')
g = cut('fsPoke', pb, (8, '*', 6, (5, (1, JETS), 0, 4), '*', 6, (5, (1, FAST), 0, 4), '*',
                       6, (5, (1, FULL), 0, 4), '*', 'dsB'),
        [('dsB', 'the `%dire` branch')], 'dispatch')
edit = lambda: (7, (10, ('*', 0, 5), 0, 1), 7, ((0, 4), 0, 3))
B = cut('dsB', g['dsB'], (11, ('*', 5, (1, DIRE), 0, 4), 7, (0, 1), 8, 'dsScc') + edit() +
        (7, (0, 1), 8, (7, (0, 1), 11, SKA, 6, (0, '*'), 'dsMono', 'dsNary')) + edit() + (8, 'dsOpt', 'dsOut'),
        [('dsScc', '`(scc-of b.ovo calls.long-ska.state sccs.cache.state)`'),
         ('dsMono', '`(compiled-mono b.ovo scc)`'), ('dsNary', '`(compiled-nary b.ovo scc)`'),
         ('dsOpt', '`~>(%ska (optimize straight))`'), ('dsOut', '`[[%ir b.ovo out ~] ..poke]`')], 'dsB')
grab(B['dsScc'], (7, (0, 1), 8, (9, cax('s6/scc-of'), 0, '*'), 9, 2, 10, (6, (0, '*'), (0, '*'), 0, '*'), 0, 2), 'dsScc')
for nm, ax in [('dsMono', cax('s3/compiled-mono')), ('dsNary', cax('s3/compiled-nary'))]:
    grab(B[nm], (8, (9, ax, 0, '*'), 9, 2, 10, (6, (0, '*'), 0, '*'), 0, 2), nm)
grab(B['dsOpt'], (11, SKA, 8, (9, cax('s5/optimize'), 0, '*'), 9, 2, 10, (6, 0, 6), 0, 2), 'dsOpt')
grab(B['dsOut'], (((1, IR), (0, '*'), (0, 2), 1, 0), 0, '*'), 'dsOut')

# +compiled-nary
cn = root('nyArm', 's3/compiled-nary', 'the arm `+compiled-nary`')
CB = gate('nyArm', cn, 'nyBat', 'the battery of `+compiled-nary`')
C = cut('nyBat', CB, (8, 'nyGet', 6, (6, (3, 0, 2), (1, 1), 1, 0), 'nyMiss', 'nyHit'),
        [('nyGet', '`s=(~(get by nary.cache.state) b)`'), ('nyHit', '`[u.s cache.state]`'),
         ('nyMiss', 'the miss: `+compile-scc`, the write of `cache.state`, `+got:by`')], 'nyBat')
M = cut('nyMiss', C['nyMiss'], (7, (0, 1), 8, 'nyCsc', 7, (10, ('*', 0, 5), 0, 1), 7, ((0, 4), 0, 3), 'nyGot', 0, '*'),
        [('nyCsc', '`(compile-scc [scc [code jets calls]:long-ska.state jets-hot.state cache.state])`'),
         ('nyGot', '`(~(got by m) b)`')], 'nyMiss')
grab(M['nyCsc'], (7, (0, 1), 8, (9, cax('s6/compile-scc'), 0, '*'), 9, 2, 10, (6, '*'), 0, 2), 'nyCsc')

# +compile-scc: the gate under its %fast hint
cs = root('cscArm', 's6/compile-scc', 'the arm `+compile-scc`')
cut('cscArm', cs, (7, (8, (1, '*'), (1, 'cscBat'), 0, 1), 11, '*', 0, 1),
    [('cscBat', 'the battery of the gate `+compile-scc`')], 'cscArm')

assert cells(g['dsB']) == 122, cells(g['dsB'])
text = K.text()
text += 'theorem bDire_dsB : bDire = dsB := by kernel_rfl\n'
text += 'theorem compK_cscArm : slot? %s compK = some cscArm := by kernel_rfl\n' % lax('s6/compile-scc')
text += 'theorem corB6_nyArm : slot? %s (C corB6 (A 0)) = some nyArm := by kernel_rfl\n' % lax('s3/compiled-nary')
sys.stdout.write(text)
