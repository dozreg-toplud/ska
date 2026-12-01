"""The cut of `+coerce-soft` (`s6/comp/$/coerce-soft`, line 6706 of desk/lib/nock-compilation.hoon),
track I7, lemmas/Compiler/CompCoerceSoft.lean (LEDGER 10 `scc`: the pessimized finish of the final
pass).  Every part is found by matching the arm against its shape (`grab`), so a moved or changed
arm fails here.  Prints the Lean text that goes between `-- BEGIN gen coercesoft` and
`-- END gen coercesoft`.

    heavy.sh 4G python3 tools/gen/coercesoft.py

    +coerce-soft                             cosArm, the gate cosBat (under `%fast`)
      =|  req                                (the push `[1 0]`)
      =^  [ned req]  gen  |-  ..             the trap cosTrap of the walk, then cosR0
        %none                                cosNone
        %this                                cosThis
        ^      =/  [h t]  ..                 cosPair: cosPHt, then cosPRest
                 the head                      cosPRecH, then cosPR1
                 the tail                      cosPRecT, then cosPFin
        %both  =^  [r h t]  gen  ..          cosBoth: cosBHd, then cosBRest
                 the head                      cosBRecH, then cosBR1
                 the tail                      cosBRecT, then cosBFin
      ?:  |(?=(~ req) dropping)  ..          cosR0: cosRTest, cosRNil, else cosR1
      =/  rin  (~(get by call.cole..) b)     cosRin, then
      =^  [kon rub]  gen  (soft-cons ..)     cosCons, then cosR2
      =^  fail  gen  (emit ~ kon ..)         cosEmit, then cosR3
      =^  first  gen  |-  ..                 cosLoop (the trap cosLTrap: cosMtc, cosLRec), then cosR4
      [[%next [[ned ~] ~ ~] [~ first]] gen]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

NONE, THIS, BOTH, TOSS = cord('none'), cord('this'), cord('both'), cord('toss')
K = Cut()
root, cut, gate = K.root, K.cut, K.gate
edit = lambda: (7, (10, ('*', 0, 5), 0, 1), 7, ((0, 4), 0, 3))

a = root('cosArm', 's6/comp/$/coerce-soft', 'the arm `+coerce-soft`')
g = cut('cosArm', a, (7, (8, (1, 'cosBunt'), (1, 'cosBat'), 0, 1), 11, '*', 0, 1),
        [('cosBunt', 'the bunt of the sample `[need-pessimized nex]`'),
         ('cosBat', 'the battery of the gate `+coerce-soft`')], 'cosArm')
B = cut('cosBat', g['cosBat'], (8, (1, 0), 7, (0, 1), 8, (7, (0, 1), 8, (1, 'cosTrap'), 9, 2, 0, 1), 'cosR0'),
        [('cosTrap', 'the trap of the walk over `need-pessimized` and `ned.nex`'),
         ('cosR0', 'after the walk: the `=^`, then `?:  |(?=(~ req) dropping)`')], 'cosBat')
T = cut('cosTrap', B['cosTrap'],
        (6, (5, (1, NONE), 0, '*'), 'cosNone', 6, (5, (1, THIS), 0, '*'), 'cosThis',
         6, (3, 0, '*'), 'cosPair', 11, (TOSS, 5, (1, BOTH), 0, '*'), 'cosBoth'),
        [('cosNone', 'the case `%none`'), ('cosThis', 'the case `%this`'), ('cosPair', 'the case of a cell'),
         ('cosBoth', 'the case `%both`')], 'cosTrap')
rec = lambda: (7, (0, 1), 9, 2, 10, ('*', 0, '*'), 10, ('*', 0, '*'), 10, (6, 0, '*'), 0, '*')
grab(T['cosNone'], (6, (5, (1, NONE), 0, '*'), (((1, NONE, 0), 0, 6), 0, '*'), 0, 0), 'cosNone')
grab(T['cosThis'], (6, (5, (1, THIS), 0, '*'), '*', 7, (0, 1), 8, (7, (0, 1), 9, '*', 0, '*'), '*'),
     'cosThis')
P = cut('cosPair', T['cosPair'], (8, 'cosPHt', 7, (0, 1), 8, 'cosPRecH', 'cosPR1'),
        [('cosPHt', '`=/  [h t]`: `ned.nex` twice when `%none`, a crash on an atom head, else `ned.nex`'),
         ('cosPRecH', 'the walk of the head'), ('cosPR1', 'after the head')], 'cosPair')
grab(P['cosPRecH'], rec(), 'cosPRecH')
P1 = cut('cosPR1', P['cosPR1'], edit() + (7, (0, 1), 8, 'cosPRecT', 'cosPR2'),
         [('cosPRecT', 'the walk of the tail'), ('cosPR2', 'after the tail')], 'cosPR1')
grab(P1['cosPRecT'], rec(), 'cosPRecT')
cut('cosPR2', P1['cosPR2'], edit() + ('cosPFin',),
    [('cosPFin', 'the `?<` and the product `[[[hed tel] req] gen]`')], 'cosPR2')
Bo = cut('cosBoth', T['cosBoth'], (7, (0, 1), 8, 'cosBHd', 'cosBR0'),
         [('cosBHd', '`=^  [r h t]  gen`: by the case of `ned.nex`'), ('cosBR0', 'after it')], 'cosBoth')
B0 = cut('cosBR0', Bo['cosBR0'], edit() + (7, (0, 1), 8, 'cosBRecH', 'cosBR1'),
         [('cosBRecH', 'the walk of the head'), ('cosBR1', 'after the head')], 'cosBR0')
grab(B0['cosBRecH'], rec(), 'cosBRecH')
B1 = cut('cosBR1', B0['cosBR1'], edit() + (7, (0, 1), 8, 'cosBRecT', 'cosBR2'),
         [('cosBRecT', 'the walk of the tail'), ('cosBR2', 'after the tail')], 'cosBR1')
grab(B1['cosBRecT'], rec(), 'cosBRecT')
cut('cosBR2', B1['cosBR2'], edit() + ('cosBFin',),
    [('cosBFin', 'the `?<` and the product `[[[%both r hed tel] req] gen]`')], 'cosBR2')

# after the walk
R0 = cut('cosR0', B['cosR0'], edit() + (6, 'cosRTest', 'cosRNil', 'cosR1'),
         [('cosRTest', '`|(?=(~ req) dropping)`'), ('cosRNil', '`[[%next [[ned ~] ~ ~] [~ then.nex]] gen]`'),
          ('cosR1', 'the tries: `rin`, `+soft-cons`, the block `fail`, the tries, the product')], 'cosR0')
grab(R0['cosRTest'], (6, (5, (1, 0), 0, 5), (1, 0), 6, (9, cax('s6/comp/$/dropping'), 0, '*'), (1, 0), 1, 1), 'cosRTest')
R1 = cut('cosR1', R0['cosR1'], (8, 'cosRin', 7, (0, 1), 8, 'cosCons', 'cosR2'),
         [('cosRin', '`(~(get by call.cole.jets.long-ska) b)`'),
          ('cosCons', '`(soft-cons ned ~ less.b)`'), ('cosR2', 'after `+soft-cons`')], 'cosR1')
grab(R1['cosCons'], (7, (0, 1), 8, (9, '*', 0, '*'), 9, 2, 10, (6, (0, '*'), (7, (0, 3), 1, 0), 0, '*'), 0, 2),
     'cosCons')
R2 = cut('cosR2', R1['cosR2'], edit() + (7, (0, 1), 8, 'cosEmit', 'cosR3'),
         [('cosEmit', '`(emit ~ kon ?~(rin [%jsp b rub] [%jsf b rub u.rin]))`'), ('cosR3', 'after the block `fail`')],
         'cosR2')
grab(R2['cosEmit'], (7, (0, 1), 8, (9, '*', 0, '*'), 9, 2, 10, (6, '*'), 0, 2), 'cosEmit')
R3 = cut('cosR3', R2['cosR3'], edit() + (7, (0, 1), 8, 'cosLoop', 'cosR4'),
         [('cosLoop', 'the tries: `req`, `nxt`, the trap'), ('cosR4', 'the product')], 'cosR3')
L = cut('cosLoop', R3['cosLoop'], (7, (0, 1), 8, (0, '*'), 8, (0, '*'), 8, (1, 'cosLTrap'), 9, 2, 0, 1),
        [('cosLTrap', 'the trap of the tries')], 'cosLoop')
LT = cut('cosLTrap', L['cosLTrap'], (6, (5, (1, 0), 0, 14), ((0, 6), 0, '*'), 7, (0, 1), 8, 'cosMtc', 'cosLRec'),
         [('cosMtc', '`(mono-try-call ned.i.req nxt [r.i.req fail])`'), ('cosLRec', 'the `=^`, then the next try')],
         'cosLTrap')
grab(LT['cosMtc'], (7, (0, 1), 8, (9, cax('s6/comp/$/mono-try-call'), 0, '*'), 9, 2, 10, (6, '*'), 0, 2), 'cosMtc')
grab(LT['cosLRec'], edit() + (9, 2, 10, (14, 0, '*'), 10, (6, 0, 2), 0, 3), 'cosLRec')

assert cells(a) == 757, cells(a)
text = K.text()
text += 'theorem cos_at : slot? %s comp.door = some cosArm := by kernel_rfl\n' % lax('s6/comp/$/coerce-soft', 'bax')
text += 'theorem cos_at\' (y : Noun) : slot? %s (C comp.door y) = some cosArm := by kernel_rfl\n' % lax('s6/comp/$/coerce-soft')
sys.stdout.write(text)
