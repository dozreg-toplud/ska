#!/usr/bin/env python3
# softrunreach.py (track S2, 2026-12-08): path-sensitive reachability of the bad reads of the
# RawInvRegData straights (aim 1 (a); README Gaps 38).  Heavy (it parses the 5.6 MB data file and
# searches paths): run it through heavy.sh 4G.
# A path from L0 carries facts on VALUES (a register is a value id; %mov and phi arguments copy it,
# %imm gives the constant (a mug, as the dump writes noun payloads), every other op a fresh value):
#   brn s z o : z => s = 0, o => s = 1 (any other value crashes);  brz s z o : z => s = 0, o => s != 0
#   eqq l r z o : z => l = r, o => l != r;  clq s z o : z => cell, o => atom.
# An edge whose facts contradict (a constant against another constant or a disequality, two values
# forced equal with different constants, cell against atom) is not followed.  Ends: don, bom, jmp,
# jmf, jsp, jsf.  The facts only cut paths that NO run takes, so a bad block not reached here is
# unreachable at run time.  Usage: softrunreach.py checks/Ska/RawInvRegData.lean IDX..   (or `fails`: the 20 of
# RawInvRegCheck FINDING 2, or `all`: every straight, the control: `ends` the returning ends reached)
# --poison: the bad blocks also those with a jump that passes `~` (static `NoPoison`); `poisons`: 21 of
# the 25 straights where a statically reachable jump does (all 25: `all --poison`; each reaches one)
# Only the registers that the tests read (closed back through %mov and phi arguments) carry facts, and
# a (block, facts of the live ones) pair is searched once.  An equal mug is taken for an equal noun at
# an %eqq whose two sides are %imm constants (the dump writes mugs, not payloads).
# 2026-12-08 tallies: on each of the 20 every bad block is unreached (332: L71, L86, the other side
# of `brz r82` where r82 = r42 passed `brn r42 L116 L93` whose side 1 is the %bom L93); control on
# all 1,076: every straight reaches a returning end, 70 have unreached blocks (352 blocks).
import re, sys
sys.setrecursionlimit(1000000)
src = open(sys.argv[1]).read()
rows = re.findall(r'\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+), "([^"]*)"\)', src)
M0, M1 = 0x79ff04e8, 0x715c2a60   # (mug 0), (mug 1)
def parse(b):
    toks = b.split('.'); pos = [0]
    def p():
        t = toks[pos[0]]; pos[0] += 1
        if t == 'c':
            h = p(); tl = p(); return (h, tl)
        return int(t)
    return p()
def lst(x):
    out = []
    while x != 0: out.append(x[0]); x = x[1]
    return out
def cord(a):
    return a.to_bytes((a.bit_length() + 7) // 8 or 1, 'little').decode('latin1') if isinstance(a, int) else None
DEST1 = {'imm', 'mov', 'inc', 'hed', 'tal'}
DEST2 = {'con', 'spy', 'nok', 'cal', 'csl'}
DEST3 = {'caf', 'cam', 'csf', 'csm'}
def dest(tag, a):
    if tag in DEST1: return a[1]
    if tag in DEST2: return a[1][1]
    if tag in DEST3: return a[1][1][0]
    return None
def edges(fin):
    """[(target jmp, test)] with test = (kind, regs, side)."""
    tag = cord(fin[0]); a = fin[1]
    if tag in ('clq', 'brn', 'brz'):
        return [(a[1][0], (tag, (a[0],), 'z')), (a[1][1], (tag, (a[0],), 'o'))]
    if tag == 'eqq':
        return [(a[1][1][0], ('eqq', (a[0], a[1][0]), 'z')), (a[1][1][1], ('eqq', (a[0], a[1][0]), 'o'))]
    if tag == 'hop':
        return [(a, None)]
    return []

class St:
    """Facts: env reg -> value id; const[v]; neq[v] set of consts; eqv union-find; cell[v] bool;
    diff: pairs of classes known different."""
    def __init__(s):
        s.env = {}; s.par = {}; s.const = {}; s.neq = {}; s.cell = {}; s.diff = set(); s.n = 0
    def copy(s):
        t = St(); t.env = dict(s.env); t.par = dict(s.par); t.const = dict(s.const)
        t.neq = {k: set(v) for k, v in s.neq.items()}; t.cell = dict(s.cell); t.diff = set(s.diff); t.n = s.n
        return t
    def fresh(s):
        s.n += 1; return s.n
    def find(s, v):
        while v in s.par: v = s.par[v]
        return v
    def val(s, r):
        if r not in s.env: s.env[r] = s.fresh()   # an argument register (or read before def)
        return s.find(s.env[r])
    def setc(s, v, c):
        v = s.find(v)
        if v in s.const: return s.const[v] == c
        if c in s.neq.get(v, ()): return False
        s.const[v] = c; return True
    def addneq(s, v, c):
        v = s.find(v)
        if s.const.get(v) == c: return False
        s.neq.setdefault(v, set()).add(c); return True
    def union(s, a, b):
        a, b = s.find(a), s.find(b)
        if a == b: return True
        if (a, b) in s.diff or (b, a) in s.diff: return False
        ca, cb = s.const.get(a), s.const.get(b)
        if ca is not None and cb is not None and ca != cb: return False
        if a in s.cell and b in s.cell and s.cell[a] != s.cell[b]: return False
        s.par[b] = a
        if cb is not None: s.const[a] = cb
        if cb is not None and cb in s.neq.get(a, ()): return False
        if ca is not None and ca in s.neq.get(b, ()): return False
        s.neq.setdefault(a, set()).update(s.neq.get(b, ()))
        if b in s.cell: s.cell[a] = s.cell[b]
        s.diff = {(s.find(x), s.find(y)) for x, y in s.diff}
        return all(x != y for x, y in s.diff)
    def test(s, t):
        kind, regs, side = t
        if kind == 'brn':
            return s.setc(s.val(regs[0]), M0 if side == 'z' else M1)
        if kind == 'brz':
            return s.setc(s.val(regs[0]), M0) if side == 'z' else s.addneq(s.val(regs[0]), M0)
        if kind == 'clq':
            v = s.val(regs[0]); w = side == 'z'
            if v in s.const: return True   # an %imm payload is mugged: atom or cell unknown, no cut
            if v in s.cell: return s.cell[v] == w
            s.cell[v] = w; return True
        if kind == 'eqq':
            a, b = s.val(regs[0]), s.val(regs[1])
            if side == 'z': return s.union(a, b)
            if a == b: return False
            ca, cb = s.const.get(a), s.const.get(b)
            if ca is not None and cb is not None: return ca != cb
            if ca is not None: return s.addneq(b, ca)
            if cb is not None: return s.addneq(a, cb)
            s.diff.add((a, b)); return True

def run(idx, cap=2000000):
    k, n, ok, pes, soft, sreq, b = rows[idx]
    B = {lab: blob for lab, blob in lst(parse(b))}
    nargs = int(n)
    defs = set()
    for lab, (par, (body, fin)) in B.items():
        defs |= set(lst(par))
        for op in lst(body):
            d = dest(cord(op[0]), op[1])
            if d is not None: defs.add(d)
    T = set()
    for lab, (par, (body, fin)) in B.items():
        for j, t in edges(fin):
            if t is not None: T |= set(t[1])
    movs = []
    for lab, (par, (body, fin)) in B.items():
        for op in lst(body):
            if cord(op[0]) == 'mov': movs.append((op[1][1], op[1][0]))
        for j, _ in edges(fin):
            for r, a in zip(lst(B[j[1]][0]), lst(j[0])):
                if a != 0: movs.append((r, a[1]))
    grow = True
    while grow:
        grow = False
        for d, src in movs:
            if d in T and src not in T: T.add(src); grow = True
    # liveness of the tracked registers (reads by tests, through %mov and phi arguments)
    live = {lab: set() for lab in B}
    grow = True
    while grow:
        grow = False
        for lab, (par, (body, fin)) in B.items():
            out = set()
            for j, t in edges(fin):
                if t is not None: out |= set(t[1])
                if j[1] not in B: continue
                tp = lst(B[j[1]][0]); lv = live[j[1]]
                out |= lv - set(tp)
                for r, a in zip(tp, lst(j[0])):
                    if r in lv and a != 0: out.add(a[1])
            for op in reversed(lst(body)):
                tag = cord(op[0]); d = dest(tag, op[1])
                if d is not None and d in out:
                    out.discard(d)
                    if tag == 'mov': out.add(op[1][0])
            out &= T
            if out != live[lab]: live[lab] = out; grow = True
    bad = set()
    for lab, (par, (body, fin)) in B.items():
        for j, _ in edges(fin):
            for a in lst(j[0]):
                if a != 0 and a[1] not in defs and a[1] >= nargs: bad.add(lab)
                if POISON and a == 0: bad.add(lab)
    seen, hit, paths, memo = set(), set(), [0], set()
    def canon(st, lv):
        ren, out = {}, []
        for r in sorted(st.env):
            if r not in lv: continue
            v = st.find(st.env[r])
            if v not in ren: ren[v] = len(ren)
            out.append((r, ren[v], st.const.get(v), frozenset(st.neq.get(v, ())), st.cell.get(v)))
        dif = frozenset((ren.get(st.find(x)), ren.get(st.find(y))) for x, y in st.diff
                        if st.find(x) in ren and st.find(y) in ren)
        return (tuple(out), dif)
    def go(lab, st, depth):
        key = (lab, canon(st, live[lab]))
        if key in memo: return
        memo.add(key)
        paths[0] += 1
        if paths[0] > cap: raise RuntimeError('cap')
        seen.add(lab)
        if lab in bad: hit.add(lab)
        par, (body, fin) = B[lab]
        for op in lst(body):
            tag = cord(op[0]); d = dest(tag, op[1])
            if d is None: continue
            if d not in T: continue
            if tag == 'imm': st.env[d] = st.fresh(); st.const[st.env[d]] = op[1][0]
            elif tag == 'mov': st.env[d] = st.val(op[1][0])
            else: st.env[d] = st.fresh()
        for j, t in edges(fin):
            s2 = st.copy()
            if t is not None and not s2.test(t): continue
            args = lst(j[0]); tgt = j[1]
            vals = [(s2.val(a[1]) if a != 0 else s2.fresh()) if r in T else None
                    for r, a in zip(lst(B[tgt][0]), args)]
            for r, v in zip(lst(B[tgt][0]), vals):
                if r in T: s2.env[r] = v
            go(tgt, s2, depth + 1)
    st = St()
    for r in range(nargs):
        if r in T: st.val(r)
    go(0, st, 0)
    allreach = set()
    todo = [0]
    while todo:
        o = todo.pop()
        if o in allreach: continue
        allreach.add(o)
        todo += [j[1] for j, _ in edges(B[o][1][1])]
    ends = sum(1 for o in seen if cord(B[o][1][1][0]) in ('don', 'jmp', 'jmf', 'jsp', 'jsf'))
    return dict(idx=idx, soft=int(soft), pes=int(pes), blocks=len(B), bad=sorted(bad & allreach), ends=ends,
                feasible_bad=sorted(hit), tracked=len(T), states=paths[0], dead=len(allreach - seen))

POISON = '--poison' in sys.argv   # the bad blocks: those whose jump passes `~` (static NoPoison)
if POISON: sys.argv.remove('--poison')
POISONS = [96, 100, 116, 141, 154, 165, 242, 268, 328, 332, 397, 470, 477, 502, 549, 550, 557, 591, 698, 747,
           954]
FAILS = [107, 129, 220, 332, 340, 362, 381, 387, 531, 591, 608, 647, 707, 890, 902, 914, 955, 992, 1017, 1043]
ids = FAILS if sys.argv[2] == 'fails' else POISONS if sys.argv[2] == 'poisons' else list(range(len(rows))) if sys.argv[2] == 'all' else [int(x) for x in sys.argv[2:]]
for i in ids:
    try:
        print(run(i))
    except RuntimeError as e:
        print(dict(idx=i, error=str(e)))
    sys.stdout.flush()
