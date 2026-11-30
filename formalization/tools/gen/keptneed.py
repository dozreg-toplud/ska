"""The nouns of `+msg-need-ord-kept` (the join of `member` since 2a5b618, README Gaps 30): the
sample bunt and the gate body cut into its tests, as Lean definitions.

    heavy.sh 3G python3 tools/gen/keptneed.py OUTDIR

writes `OUTDIR/keptneed.lean`.  The arm is a plain gate `[8 [1 BUNT] [1 BODY] 0 1]` (no `%fast`
hint), found by its Hoon path.  The body is `[7 [0 1] [6 [5 [0 12] [0 26]] [0 12] REST]]`
(`?:  =(new old)  new`), and REST is `[6 THIS [0 26] [6 OR3 CALL [11 [%memo 1 0] CELLS]]]`:
`old` is `%this` (`keptThis`); `old` `%none` or `new` `%none` / `%this` (`keptOr3`), then
`(msg-need-ord new old less)` (`keptCall`); the cells under the `~+` (`keptCells`, the same noun
as `msgCells` of `+msg-need-ord`: its recursive calls go to the gate itself, `[9 2 ..]` of
`[0 1]`)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nouns import *

OUT = sys.argv[1] if len(sys.argv) > 1 else '.'
P = 's6/msg-need-ord-kept'


def seq(n, k):
    """[a b c ... z] as a list of k elements, the last the rest."""
    out = []
    n = norm(n)
    for _ in range(k - 1):
        assert n[0] == 'C', n
        out.append(norm(n[1]))
        n = norm(n[2])
    out.append(n)
    return out


def emit(f, defs):
    subs = []
    for name, n, doc in defs:
        f.write('/-- %s -/\n' % doc)
        f.write('def %s : Noun :=\n  %s\n\n' % (name, lean(n, subs)))
        subs.insert(0, (name, n))


A = lambda v: ('A', v)
_, bunt, b = seq(arm('s6/msg-need-ord-kept'), 3)   # [8 [1 BUNT] [1 BODY] 0 1]
expect(bunt, (1, '*'), P + ' bunt')
expect(b, ((1, '*'), (0, 1)), P + ' gate')
body = norm(norm(b[1])[2])
_, _, b1 = seq(body, 3)                      # [7 [0 1] B1]
_, test, yes, rest = seq(b1, 4)              # [6 [5 [0 12] 0 26] [0 12] REST]
assert show(test, names=False) == '[5 [0 12] 0 26]', show(test, names=False)
assert show(yes, names=False) == '[0 12]'
_, tThis, yOld, r2 = seq(rest, 4)            # [6 THIS [0 26] R2]
assert show(tThis, names=False) == '[5 [1 0x73696874] 0 52]', show(tThis, names=False)
assert show(yOld, names=False) == '[0 26]'
_, or3, call, r3 = seq(r2, 4)                # [6 OR3 CALL R3]
_, memo, cells = seq(r3, 3)                  # [11 [%memo 1 0] CELLS]
assert show(memo, names=False) == '[0x6f6d656d 1 0]', show(memo, names=False)
expect(cells, (6, '*'), P + ' cells')
with open(os.path.join(OUT, 'keptneed.lean'), 'w') as f:
    emit(f, [
        ('keptThis', tThis, '`?=(%this -.old)`.'),
        ('keptCells', cells, 'The cells of `+msg-need-ord-kept` (under its `~+`).'),
        ('keptCall', call, '`(msg-need-ord new old less)`.'),
        ('keptOr3', or3, '`?|(?=(%none -.old) ?=(%none -.new) ?=(%this -.new))`.'),
        ('keptRest', rest, 'The branches of `+msg-need-ord-kept` after `?:  =(new old)  new`.'),
        ('keptBody', body, 'The gate body of `+msg-need-ord-kept`.'),
        ('keptBunt', norm(bunt)[2], 'Its sample bunt.'),
    ])
print('ok')
