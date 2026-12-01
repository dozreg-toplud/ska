#!/usr/bin/env python3
# Track T4 (README Gaps 34): the block-graph invariant that `+to-straight` asks, on every
# `+run:comp` of the dump of `fragfdump.py` (out.txt, see there), before (bl0, bo0) and after
# (bl, bo1) each run in mode %run:  `heavy.sh 4G python3 tools/hoon/bgcheck.py out.txt`
# State clauses (`lemmas/Ska/StraightTotal.lean`): no %lti, every label in [1, bo) has a block
# (hole), every jump leads to a block in [1, bo) (jb, missing), a jump with arguments meets a
# block with as many parameters (args-*), no cycle of passed blocks (no parameter, no op, %hop).
# Also the label certificate `LB` (lb-self, lb).
# Frame clauses: a block stays, an end that is not a %hop stays, parameters and bodies do not
# shrink, a passed block that was there keeps its target or hops to a block that is not a %hop.
# Prints the count of runs and, per violated clause, the count and a witness (none on 8,024 runs;
# `info:fin-changed` counts the runs that re-point an old block).
# T5: the clauses `runEnds` rests on (`Full`, `ChainsEnd`, the fields `nh` and `byp` of `Up`,
# `lemmas/Ska/RunTotal.lean`) are hole, missing, cycle, nothop-changed, byp-frame, lost; the block
# of `%bom [~ x]` counts as a jump.  On the wider driver (`--gen`, below: calls, hints, `%12`,
# `%mean`, `[0 0]`; 660 formulas, 65,534 runs, 1,476 of a direct call) none of them is violated;
# `body-shrunk` IS (28 runs: `+insert-hop` moves the body of a lazy block that has ops to the label it fills), and
# nothing rests on it.
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fragfdump as F

def jumps(fin):
    """[(args_len, there)] of a terminator, and the label of `%bom [~ x]`."""
    out = []
    def walk(x):
        if isinstance(x, list):
            th = F.get(x, 'there')
            if th is not None and isinstance(th, str) and th.startswith('0w'):
                a = F.get(x, 'args')
                out.append((len(a) if isinstance(a, list) else 0, F.uw(th)))
                return
            for y in x:
                walk(y)
    walk(fin)
    if isinstance(fin, list) and fin and fin[0] == '%bom':   # `[%bom o=[~ 0wx]]`: chased as a jump
        for y in fin[1:]:
            if isinstance(y, list) and len(y) == 2 and y[0] == '~' and isinstance(y[1], str) and y[1].startswith('0w'):
                out.append((0, F.uw(y[1])))
    return out

def blocks(rec, key):
    out = {}
    for b in F.get(rec, key) or []:
        if not isinstance(b, list):
            continue
        k = F.get(b, 'p'); q = F.get(b, 'q')
        if k is None:
            continue
        par = F.get(q, 'par'); body = F.get(q, 'body'); fin = F.get(q, 'fin')
        out[F.uw(k)] = (len(par) if isinstance(par, list) else 0, len(body) if isinstance(body, list) else 0, fin)
    return out

def byp(b):
    return b[0] == 0 and b[1] == 0 and b[2][0] == '%hop'

def state(bl, bo):
    """returns dict of violated clauses"""
    bad = set()
    if bo < 1: bad.add('bo')
    for k, b in bl.items():
        if not (1 <= k < bo): bad.add('label')
        if b[2][0] == '%lti': bad.add('lti')
        if b[2][0] == '%bom' and b[2][1:] != ['o=~']:
            bad.add('info:bom-some')
            if not jumps(b[2]): bad.add('bom-unread')
        for (n, t) in jumps(b[2]):
            if not (1 <= t < bo): bad.add('jb')
            if t not in bl: bad.add('missing')
            elif n and bl[t][0] == 0: bad.add('args-noparam')
            elif n != bl[t][0] and n: bad.add('args-len')
            elif n == 0 and bl[t][0]: bad.add('noargs-param')
    for o in range(1, bo):
        if o not in bl: bad.add('hole')
    # byp chains
    for k in bl:
        seen = set(); x = k
        while x in bl and byp(bl[x]):
            if x in seen:
                bad.add('cycle'); break
            seen.add(x); x = jumps(bl[x][2])[0][1]
    # the label certificate `LB` of `StraightTotal.lean`
    def nxt(x):
        return jumps(bl[x][2])[0][1] if x in bl and byp(bl[x]) else None
    for x in bl:
        y = nxt(x)
        if y is None: continue
        if y == x: bad.add('lb-self')
        if x < y:
            z = nxt(y)
            if z is None or z < x: continue
            u = nxt(z)
            if not (z < y and (u is None or u < x or (u in bl and bl[u][2][0] != '%hop'))):
                bad.add('lb')
            if z > x: bad.add('info:join-above-kid')
    return bad

def frame(b0, b1, bo0):
    bad = set()
    for k, b in b0.items():
        if k not in b1: bad.add('lost'); continue
        c = b1[k]
        if b[2][0] != '%hop' and c[2] != b[2]: bad.add('nothop-changed')
        if c[0] < b[0]: bad.add('par-shrunk')
        if c[1] < b[1]: bad.add('body-shrunk')
        if byp(c):
            y = jumps(c[2])[0][1]
            if not (byp(b) and jumps(b[2])[0][1] == y) and not (y in b1 and b1[y][2][0] != '%hop'):
                bad.add('byp-frame')
        if c[2] != b[2]:
            bad.add('info:fin-changed')
            if c[2][0] == '%hop' and b[2][0] == '%hop' and jumps(c[2])[0][1] == jumps(b[2])[0][1]:
                bad.add('info:args-only')
    for k in b1:
        if k not in b0 and k < bo0: bad.add('new-below-bo0')
    return bad

def main(path):
    t = open(path).read()
    recs = [' '.join(r.split()) for r in re.split(r'\n(?=\[)', t)]
    n = 0; cnt = {}; wit = {}
    for r in recs:
        if not (r.startswith('[ %rn') or r.startswith('[%rn')):
            continue
        tk = F.toks(r)
        if tk.count('[') + tk.count('~[') != tk.count(']'):
            continue
        rec = F.parse(tk)
        if rec[1] != '%run' or F.get(rec, 'bl0') is None:
            continue
        n += 1
        b0 = blocks(rec, 'bl0'); b1 = blocks(rec, 'bl'); bo0 = F.uw(F.get(rec, 'bo0')); bo1 = F.uw(F.get(rec, 'bo1'))
        for tag, s in (('before', state(b0, bo0)), ('after', state(b1, bo1)), ('frame', frame(b0, b1, bo0))):
            for x in s:
                cnt[(tag, x)] = cnt.get((tag, x), 0) + 1
                wit.setdefault((tag, x), ' '.join(F.flat(F.get(rec, 'nomm'), []))[:100])
    print('runs', n)
    for k in sorted(cnt):
        print(k, cnt[k], wit[k])

# The wider driver (track T5): the phase F formulas with direct calls, hints (`%11` static and
# dynamic, `%12`, `%mean` with a constant trap and with a computed one) and `[0 0]`, at the top,
# in the part before the fork, and in the branches.  `bgcheck.py --gen OUTDIR K N` writes
# OUTDIR/lib.hoon and OUTDIR/ck.hoon with the formulas whose index is K modulo N (several runs).
def call(x):
    """a direct call of an arm that runs `x` on the caller's subject (`[9 2 ..]` of a constant
    battery).  The arm calls itself, so that `+inlined` leaves the call in the nomm."""
    return '[7 [[1 [6 [3 [0 6]] [9 2 [10 [6 [0 13]] [0 1]]] [7 [0 3] %s]]] [0 1]] [9 2 [0 1]]]' % x

WRAP = [lambda x: '[11 7.303.014 %s]' % x,                      # static hint
        lambda x: '[11 [7.303.014 [4 [0 1]]] %s]' % x,          # dynamic hint
        lambda x: '[11 [1.851.876.717 [1 [[1 7] 0]]] %s]' % x,  # %mean, a constant trap
        lambda x: '[11 [1.851.876.717 [[1 [4 [0 3]]] [0 1]]] %s]' % x,  # %mean, a trap over the subject
        lambda x: '[12 [1 0] %s]' % x,                          # %12
        call,
        lambda x: '[6 [3 [0 1]] [0 0] %s]' % x,                 # [0 0] in a branch
        lambda x: '[7 %s [0 1]]' % x]

def wide():
    PS, QS = F.PS, F.QS
    fols = []
    for i, p in enumerate(PS):
        for j, q in enumerate(QS):
            w = WRAP[(i + j) % len(WRAP)]; v = WRAP[(i + 2 * j + 3) % len(WRAP)]
            fols.append('[7 %s %s]' % (w(p), q))            # in the part before the fork
            fols.append('[7 %s %s]' % (p, w(q)))            # around the fork
            fols.append(w('[7 %s %s]' % (p, q)))            # at the top
            fols.append('[7 %s [6 [3 [0 1]] %s %s]]' % (v(p), w(q), v(QS[(j + 1) % len(QS)])))  # in the branches
            fols.append('[7 %s [6 [3 %s] %s [0 0]]]' % (p, call('[0 1]'), w(q)))
    return fols

if sys.argv[1] == '--gen':
    k, n = int(sys.argv[3]), int(sys.argv[4])
    F.gen(sys.argv[2], [f for i, f in enumerate(wide()) if i % n == k])
else:
    main(sys.argv[1])
