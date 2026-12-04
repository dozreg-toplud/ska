"""The nouns of `+meet-sure` (the arm `s6/meet-sure` of `K`, a plain gate), cut into its parts,
as Lean definitions.

    tools/capped.sh -m 3G python3 tools/gen/meetsure.py OUTDIR

writes `OUTDIR/meetsure.lean` (spliced into `lemmas/Compiler/CompMeetSure.lean`).  The arm is
`[8 [1 BUNT] [1 BODY] 0 1]` and `BODY` is

    [6 =(a b) a  6 NONE [1 %none 0]  6 THIS [1 %this 0]  8 CONS END]

`CONS` the `+cons-need` of the two recursive calls (on the `+hed-need-ord`s and on the
`+tel-need-ord`s), `END` the `?@  -.x  [%this ~]` and the `%both`.  Each part is named inside
the larger ones (by structural equality), so that the arm in the pill is a `kernel_rfl` fact
about the definitions."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

OUT = sys.argv[1] if len(sys.argv) > 1 else '.'


def emit(f, defs):
    subs = []
    for name, n, doc in defs:
        f.write('/-- %s -/\n' % doc)
        f.write('def %s : Noun :=\n  %s\n\n' % (name, lean(n, subs)))
        subs.insert(0, (name, n))


g = grab(arm('s6/meet-sure'), (8, (1, 'bunt'), (1, 'body'), 0, 1), 'meet-sure')
body = g['body'][0]
b = grab(body, (6, (5, (0, 12), 0, 13), (0, 12), 6, 'none', (1, 0x656e6f6e, 0), 6, 'this', (1, 0x73696874, 0),
                8, 'cons', 'end'), 'the body of meet-sure')
rest = slot(b['cons'][1] // 4, body)
expect(rest, (8, '*'), 'the push of x')

with open(os.path.join(OUT, 'meetsure.lean'), 'w') as f:
    emit(f, [
        ('msNone', b['none'][0], '`|(?=(%none -.a) ?=(%none -.b))`.'),
        ('msThis', b['this'][0], '`|(?=(%this -.a) ?=(%this -.b))`.'),
        ('msCons', b['cons'][0], '`x`: `+cons-need` of the two recursive calls, on the `+hed-need-ord`s and on the '
                                 '`+tel-need-ord`s.'),
        ('msEnd', b['end'][0], '`?@  -.x  [%this ~]`, then `[%both x]` when both sides are `%both`, else `x`.'),
        ('msRest', rest, 'Past the tests on `%none` and `%this`: the push of `x` and the end.'),
        ('msBody', body, 'The gate body of `+meet-sure`.'),
        ('msBunt', g['bunt'][0], 'Its sample bunt.'),
    ])
