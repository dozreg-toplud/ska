#!/usr/bin/env python3
# softhintbr.py (track SH1, 2026-12-09): the bracket of the trace hints (`Opt.TrimBr`, `Ska/OptTrim.lean`) on the
# RawInvRegData straights, static and PATH-SENSITIVE, and what `+trim-trace-hints` drops from them (README Gaps SH1).
# Heavy (it parses the 5.6 MB data file): run it through heavy.sh 4G.
# Usage: softhintbr.py checks/Ska/RawInvRegData.lean IDX..   (or `fails`: the 12 of RawInvRegCheck FINDING 1,
# `hmp`: the 20 with a `%hmp`, `all`: every straight)
# Per straight it prints:
#   static : the first failure of the static bracket (as `trimBrB`): (block, where, detail), `ok` if none
#   pathR  : the bracket along every path the loobean facts allow (the facts of tools/hoon/softrunreach.py),
#            keys with REGISTERS as `brOp` compares them: the failures (block, where, detail), `ok` if none
#   pathV  : the same with the registers of a key read as VALUES (a %mov or a phi argument copies a value)
#   drops  : the hint ops `+trim-trace-hints` drops on the raw straight (the model `Opt.trimTraceHints`:
#            the counts walk over the reachable blocks in topological order; dropped = opened and not unsafe)
#   keptE  : the static bracket with the keys the walk KEEPS erased to keyless frames (`TrimBrE`, Glue/SoftHintBr.lean,
#            at E = the kept keys): `ok` or the first failure
#   meanE  : the same at E = the keys of the soft %mean (`SoftMeanKeys`: every `%defer` key, and the `%clue %mean`
#            keys of a `%hdp` whose register is passed to a parameter, or of a `%hde` of a parameter)
# The facts module is softrunreach.py's prelude (its definitions before `run`), executed here, not copied.
import os, sys
sys.setrecursionlimit(1000000)
_here = os.path.dirname(os.path.abspath(__file__))
_src = open(os.path.join(_here, 'softrunreach.py')).read()
_ns = {'__name__': 'softrunreach_prelude'}
exec(compile(_src[:_src.index('\ndef run(')], 'softrunreach.py', 'exec'), _ns)
rows, parse, lst, cord, dest, edges, St = (_ns[k] for k in ('rows', 'parse', 'lst', 'cord', 'dest', 'edges', 'St'))

KEYLESS = ('hunk', 'hand', 'lose')

def tkey(op):
    """`traceKey`: (opens, key) or None; a key holds registers as ('r', reg)."""
    tag = cord(op[0]); a = op[1]
    if tag in ('hdp', 'hde'):
        n = cord(a[0])
        if n in ('spot', 'mean'):
            return (tag == 'hdp', ('clue', n, a[1][0]))
        return None
    if tag in ('hmp', 'hme'):
        return (tag == 'hmp', ('defer', a[0], tuple(lst(a[1][0])), a[1][1]))
    if tag in ('hcp', 'hce'):
        return (tag == 'hcp', ('konst', a[0], a[1]))
    return None

def keyless(op):
    tag = cord(op[0])
    if tag in ('hdp', 'hde') and cord(op[1][0]) in KEYLESS:
        return tag == 'hdp'
    return None

def keyregs(k):
    if k[0] == 'clue': return [k[2]]
    if k[0] == 'defer': return list(k[2])
    return []

NOTCRASH = {'imm', 'mov', 'con', 'hed', 'tal', 'hsp', 'hse', 'hdp', 'hde', 'hmp', 'hme', 'hcp', 'hce', 'equ'}
QUIET = {'clq', 'eqq', 'brz', 'hop'}

def br_op(g, op, E=frozenset(), kmap=None, norm=None):
    """`brOp` with the keys of E as keyless frames; kmap maps a key to the frame label (values for pathV), norm
    renormalizes a stored label (values merged since the push).  Returns (new stack, None) or (None, failure)."""
    if norm is not None and g: g = (norm(g[0]),) + g[1:]
    tk = tkey(op)
    if tk is not None:
        opn, k = tk
        lab = k if kmap is None else kmap(k)
        if k in E:
            if opn: return (None,) + g, None
            if g and g[0] is None: return g[1:], None
            return None, ('pop-erased', g[0] if g else 'empty', k)
        if opn: return (lab,) + g, None
        if g and g[0] == lab: return g[1:], None
        return None, ('pop', g[0] if g else 'empty', lab)
    kl = keyless(op)
    if kl is True: return (None,) + g, None
    if kl is False:
        if g and g[0] is None: return g[1:], None
        return None, ('pop-keyless', g[0] if g else 'empty')
    return g, None

def blocks_of(idx):
    k, n, ok, pes, soft, sreq, b = rows[idx]
    B = {lab: (lst(par), lst(body), fin) for lab, (par, (body, fin)) in lst(parse(b))}
    return B, int(n), dict(mono=int(k), pes=int(pes), soft=int(soft))

def jumps(fin):
    return [j for j, _ in edges(fin)]

def reach(B):
    seen, todo = set(), [0]
    while todo:
        o = todo.pop()
        if o in seen or o not in B: continue
        seen.add(o); todo += [j[1] for j in jumps(B[o][2])]
    return seen

def static(B, E=frozenset()):
    """`trimBrB`: the stack of every reachable block forced from block 0; the first failure."""
    K = {0: ()}; todo = [0]; done = set()
    while todo:
        o = todo.pop(0)
        if o in done or o not in B: continue
        done.add(o)
        g = K[o]
        for i, op in enumerate(B[o][1]):
            g, err = br_op(g, op, E)
            if err: return (o, i, err)
        for j in jumps(B[o][2]):
            t = j[1]
            if t not in K: K[t] = g; todo.append(t)
            elif K[t] != g: return (t, 'join', ('from', o, g, 'had', K[t]))
    return 'ok'

def topo(B, R):
    indeg = {o: 0 for o in R}
    for o in R:
        for j in jumps(B[o][2]):
            if j[1] in R: indeg[j[1]] += 1
    out, todo = [], [o for o in sorted(R) if indeg[o] == 0]
    while todo:
        o = todo.pop(0); out.append(o)
        for j in jumps(B[o][2]):
            if j[1] in R:
                indeg[j[1]] -= 1
                if indeg[j[1]] == 0: todo.append(j[1])
    return out

def trim_walk(B):
    """`trimWalk`, `trimOpened`: (unsafe keys, opened keys)."""
    R = reach(B); tp = topo(B, R)
    preds = {o: [] for o in R}
    for o in R:
        for j in jumps(B[o][2]):
            if j[1] in R: preds[j[1]].append(o)
    out, uns = {}, set()
    for o in tp:
        opn = {}
        for p in preds[o]:
            for k, c in out.get(p, {}).items(): opn[k] = max(opn.get(k, 0), c)
        for op in B[o][1]:
            tk = tkey(op)
            if tk is not None:
                opn_, k = tk
                if opn_: opn[k] = opn.get(k, 0) + 1
                elif opn.get(k, 0) <= 1: opn.pop(k, None)
                else: opn[k] -= 1
            elif cord(op[0]) not in NOTCRASH:
                uns |= {k for k, c in opn.items() if c > 0}
        if cord(B[o][2][0]) not in QUIET:
            uns |= {k for k, c in opn.items() if c > 0}
        out[o] = opn
    opened = {tkey(op)[1] for o in B for op in B[o][1] if tkey(op) and tkey(op)[0]}
    return uns, opened

def soft_mean_keys(B):
    """`SoftMeanKeys`: every %defer key, and a %clue %mean key whose register is a jump argument (the push of
    `+soft-emit`'s fail block) or a block parameter (the pop of its epilogue)."""
    pars = {r for o in B for r in B[o][0]}
    args = {a[1] for o in B for j in jumps(B[o][2]) for a in lst(j[0]) if a != 0}
    E = set()
    for o in B:
        for op in B[o][1]:
            tk = tkey(op)
            if tk is None: continue
            k = tk[1]
            if k[0] == 'defer': E.add(k)
            if k[0] == 'clue' and k[1] == 'mean' and (k[2] in pars or k[2] in args): E.add(k)
    return frozenset(E)

def path(B, nargs, values, cap=3000000):
    """The bracket along every path the facts allow; `values`: the registers of a key as values."""
    # tracked registers: those the tests read and those the keys read, closed back through %mov and phis
    T = set()
    for o in B:
        for j, t in edges(B[o][2]):
            if t is not None: T |= set(t[1])
        for op in B[o][1]:
            tk = tkey(op)
            if tk is not None and values: T |= set(keyregs(tk[1]))
    movs = []
    for o in B:
        for op in B[o][1]:
            if cord(op[0]) == 'mov': movs.append((op[1][1], op[1][0]))
        for j in jumps(B[o][2]):
            if j[1] in B:
                for r, a in zip(B[j[1]][0], lst(j[0])):
                    if a != 0: movs.append((r, a[1]))
    grow = True
    while grow:
        grow = False
        for d, s in movs:
            if d in T and s not in T: T.add(s); grow = True
    # liveness of the tracked registers
    reads = {}
    for o in B:
        rd = set()
        for op in B[o][1]:
            tk = tkey(op)
            if tk is not None and values: rd |= set(keyregs(tk[1]))
        reads[o] = rd
    live = {o: set() for o in B}
    grow = True
    while grow:
        grow = False
        for o in B:
            par, body, fin = B[o]
            out = set()
            for j, t in edges(fin):
                if t is not None: out |= set(t[1])
                if j[1] not in B: continue
                tp = B[j[1]][0]; lv = live[j[1]]
                out |= lv - set(tp)
                for r, a in zip(tp, lst(j[0])):
                    if r in lv and a != 0: out.add(a[1])
            for op in reversed(body):
                tag = cord(op[0]); d = dest(tag, op[1])
                if d is not None and d in out:
                    out.discard(d)
                    if tag == 'mov': out.add(op[1][0])
                tk = tkey(op)
                if tk is not None and values: out |= set(keyregs(tk[1]))
            out &= T
            if out != live[o]: live[o] = out; grow = True
    fails, memo, n = [], set(), [0]
    def kmapper(st):
        if not values: return None
        def km(k):
            if k[0] == 'clue': return ('clue', k[1], ('v', st.val(k[2])))
            if k[0] == 'defer': return ('defer', k[1], tuple(('v', st.val(r)) for r in k[2]), k[3])
            return k
        return km
    def normer(st):
        if not values: return None
        def nf(x):
            if isinstance(x, tuple) and len(x) == 2 and x[0] == 'v': return ('v', st.find(x[1]))
            if isinstance(x, tuple): return tuple(nf(y) for y in x)
            return x
        return nf
    def canon(st, lv, g):
        ren, out = {}, []
        for r in sorted(st.env):
            if r not in lv: continue
            v = st.find(st.env[r])
            if v not in ren: ren[v] = len(ren)
            out.append((r, ren[v], st.const.get(v), frozenset(st.neq.get(v, ())), st.cell.get(v)))
        dif = frozenset((ren.get(st.find(x)), ren.get(st.find(y))) for x, y in st.diff
                        if st.find(x) in ren and st.find(y) in ren)
        def cv(x):
            if isinstance(x, tuple) and len(x) == 2 and x[0] == 'v':
                v = st.find(x[1])
                if v not in ren: ren[v] = len(ren)
                return ('v', ren[v])
            if isinstance(x, tuple): return tuple(cv(y) for y in x)
            return x
        return (tuple(out), dif, cv(g))
    def go(o, st, g):
        key = (o, canon(st, live[o], g))
        if key in memo: return
        memo.add(key)
        n[0] += 1
        if n[0] > cap: raise RuntimeError('cap')
        par, body, fin = B[o]
        for i, op in enumerate(body):
            g2, err = br_op(g, op, kmap=kmapper(st), norm=normer(st))
            if err:
                fails.append((o, i, err)); return
            g = g2
            tag = cord(op[0]); d = dest(tag, op[1])
            if d is None or d not in T: continue
            if tag == 'imm': st.env[d] = st.fresh(); st.const[st.env[d]] = op[1][0]
            elif tag == 'mov': st.env[d] = st.val(op[1][0])
            else: st.env[d] = st.fresh()
        for j, t in edges(fin):
            s2 = st.copy()
            if t is not None and not s2.test(t): continue
            tgt = j[1]
            vals = [(s2.val(a[1]) if a != 0 else s2.fresh()) if r in T else None
                    for r, a in zip(B[tgt][0], lst(j[0]))]
            for r, v in zip(B[tgt][0], vals):
                if r in T: s2.env[r] = v
            go(tgt, s2, g)
    st = St()
    for r in range(nargs):
        if r in T: st.val(r)
    go(0, st, ())
    return fails, n[0]

def short(x):
    """A failure with the bells and formulas (nouns) cut to their mugs' last digits."""
    if isinstance(x, tuple) and len(x) == 4 and x[0] == 'defer':
        return ('defer', '..', x[2], '..')
    if isinstance(x, tuple): return tuple(short(y) for y in x)
    return x

def report(idx):
    B, nargs, cls = blocks_of(idx)
    st = static(B)
    uns, opened = trim_walk(B)
    dropped = opened - uns
    drops = [(o, i, short(tkey(op)[1])) for o in sorted(B) for i, op in enumerate(B[o][1])
             if tkey(op) and tkey(op)[1] in dropped]
    kept = frozenset({tkey(op)[1] for o in B for op in B[o][1] if tkey(op)} - dropped)
    sm = soft_mean_keys(B)
    res = dict(idx=idx, blocks=len(B), **cls, static=short(st), keptE=short(static(B, kept)),
               meanE=short(static(B, sm)), meanE_dropped=sorted(short(k) for k in sm & dropped),
               drops=len(drops), dropKeys=sorted({d[2][0] + (':' + d[2][1] if d[2][0] == 'clue' else '') for d in drops}))
    for nm, v in (('pathR', False), ('pathV', True)):
        try:
            f, nst = path(B, nargs, v)
            res[nm] = 'ok' if not f else short(sorted(set(f))[:3]) + ['n=%d' % len(set(f))]
            res[nm + '_states'] = nst
        except RuntimeError as e:
            res[nm] = 'error ' + str(e)
    return res

FAILS = [96, 116, 165, 268, 328, 477, 550, 557, 591, 800, 867, 984]
if __name__ == '__main__':
    arg = sys.argv[2]
    if arg == 'fails': ids = FAILS
    elif arg == 'hmp':
        ids = [i for i in range(len(rows)) if 'hmp' in str(rows[i][6]) or True]
        ids = [i for i in ids if any(tkey(op) and tkey(op)[1][0] == 'defer'
                                     for o, b in blocks_of(i)[0].items() for op in b[1])]
    elif arg == 'all': ids = list(range(len(rows)))
    else: ids = [int(x) for x in sys.argv[2:]]
    tally = {}
    for i in ids:
        r = report(i)
        if arg != 'all' or r['static'] != 'ok' or r['pathR'] != 'ok' or r['pathV'] != 'ok' or r['keptE'] != 'ok' \
                or r['meanE'] != 'ok' or r['meanE_dropped']:
            print(r)
        for nm in ('static', 'pathR', 'pathV', 'keptE', 'meanE'):
            tally[nm + '_fail'] = tally.get(nm + '_fail', 0) + (r[nm] != 'ok')
        tally['meanE_dropped'] = tally.get('meanE_dropped', 0) + (len(r['meanE_dropped']) != 0)
        tally['with_drops'] = tally.get('with_drops', 0) + (r['drops'] != 0)
        sys.stdout.flush()
    print('TALLY', len(ids), tally)
