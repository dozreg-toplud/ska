"""The arm table and the pill's nouns by Hoon path.

    from pilltab import *

`load_pill(path)`: cue a steel pill and run its formula on its trap (the
SKA core, `core` of proofs/generated/Pill).  `load_table(path)`: the JSON of
proofs/generated/tools/pillarms/armtab.json (written by armtab.py from proofs/generated/tools/pillarms/armtab.hoon).
`locate(table, core)`: for every core path its battery and for every arm path
its formula, as noun ids of proofs/generated/tools/nouns.py (hash-consed: two pills cued in one
process share their equal subtrees, so equality is `==` of ids).
`lean_names(dir)`: the nouns of a generated proofs/generated/Pill directory, noun id
-> names.  A script that imports this library loads the whole pill: run it under a
memory cap, for example `proofs/generated/tools/capped.sh 4G` (peak 0.17 GB for one pill and its
proofs/generated/Pill, 0.21 GB for switch.py's two: proofs/generated/tools/nouns.py hash-conses, so each
distinct noun exists once).
"""
import glob
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import nouns as N                                   # noqa: E402
from nouns import NODES, atom, cell, head, tail     # noqa: E402

FORM = os.path.normpath(os.path.join(HERE, '..', '..', '..', '..'))


def load_pill(path):
    data = open(path, 'rb').read()
    root = N.cue(data)
    nok = head(tail(root))
    trap = head(tail(tail(root)))
    core = N.nock(cell(trap, atom(0)), nok)
    return dict(root=root, nok=nok, trap=trap, core=core, path=path,
                sha=hashlib.sha256(data).hexdigest(), size=len(data))


def load_table(path=None):
    return json.load(open(path or os.path.join(HERE, 'armtab.json')))


def slot_or_none(ax, i):
    for b in bin(ax)[3:]:
        n = NODES[i]
        if type(n) is int:
            return None
        i = n[1] if b == '1' else n[0]
    return i


def covers(bat, axes):
    """the battery `bat` has its arms exactly at `axes` (battery axes): every
    node above an arm is a cell with both sides used, every arm a cell"""
    todo = [(bat, sorted(axes))]
    while todo:
        i, axs = todo.pop()
        if type(NODES[i]) is int:
            return False
        if axs == [1]:
            continue
        if 1 in axs:
            return False
        lft, rgt = [], []
        for a in axs:
            b = bin(a)[3:]
            r = int('1' + b[1:], 2)
            (lft if b[0] == '0' else rgt).append(r)
        if not lft or not rgt:
            return False
        todo.append((head(i), lft))
        todo.append((tail(i), rgt))
    return True


ZERO1 = None


def builder_battery(f):
    """the battery that the formula f quotes as the core it returns: f is
    [[1 bat] 0 1] under 7s and 8s, a %fast hint [7 b [11 h 0 1]] read as b"""
    global ZERO1
    if ZERO1 is None:
        ZERO1 = cell(atom(0), atom(1))
    for _ in range(256):
        n = NODES[f]
        if type(n) is int:
            return None
        h, t = n
        hn = NODES[h]
        if type(hn) is tuple:
            if NODES[hn[0]] == 1 and t == ZERO1:
                return hn[1]
            return None
        if type(NODES[t]) is int:
            return None
        if hn == 7:
            a, b = NODES[t]
            bn = NODES[b]
            if type(bn) is tuple and NODES[bn[0]] == 11 and type(NODES[bn[1]]) is tuple \
                    and NODES[bn[1]][1] == ZERO1:
                f = a
            else:
                f = b
            continue
        if hn == 8:
            b, c = NODES[t]
            bn = NODES[b]
            # [8 [1 bat] 0 1], or with a hint [8 [1 bat] 11 h 0 1]: the core
            # [bat subject]
            if type(bn) is tuple and NODES[bn[0]] == 1 and (c == ZERO1 or (
                    type(NODES[c]) is tuple and NODES[NODES[c][0]] == 11
                    and type(NODES[NODES[c][1]]) is tuple and NODES[NODES[c][1]][1] == ZERO1)):
                return bn[1]
            f = c
            continue
        if hn == 11:
            f = NODES[t][1]
            continue
        return None
    return None


def nock_cores(f):
    """the cores that the formula f builds, in the order it runs them, not
    looking inside a quoted battery: (battery, kicked) for [[1 B] 0 1] and
    for [8 [1 B] X]; kicked if X is [9 a 0 1] (or a hint on it), which runs
    an arm of the core at once (|-, |^).  A constant cell pushed by a =/ is a
    candidate too: match_inner pairs by shape and order"""
    global ZERO1
    if ZERO1 is None:
        ZERO1 = cell(atom(0), atom(1))

    def on_core(x):
        """x runs on the core just built: None if not, else whether it kicks"""
        n = NODES[x]
        if x == ZERO1:
            return False
        if type(n) is not tuple or type(NODES[n[1]]) is not tuple:
            return None
        op, (a, b) = NODES[n[0]], NODES[n[1]]
        if op == 9 and b == ZERO1:
            return True
        if op == 11:
            return on_core(b)
        return None

    def quoted(x):
        n = NODES[x]
        if type(n) is tuple and NODES[n[0]] == 1 and type(NODES[n[1]]) is tuple:
            return n[1]
        return None
    out = []
    todo = [f]
    while todo:
        f = todo.pop()
        n = NODES[f]
        if type(n) is int:
            continue
        h, t = n
        hn = NODES[h]
        if type(hn) is tuple:
            q = quoted(h)
            if q is not None and t == ZERO1:
                out.append((q, False))
                continue
            todo += [t, h]
            continue
        tn = NODES[t]
        if type(tn) is int or hn in (0, 1):
            continue
        if hn == 8:
            # [8 [1 B] X]: X runs on the core [B subject] (a =< or a |% under
            # it comes out so); X may build more cores
            q = quoted(tn[0])
            x = NODES[tn[1]]
            if q is not None and type(x) is tuple and x[1] == ZERO1 and quoted(x[0]) is not None:
                # a gate [8 [1 sample] [1 B] 0 1]: the core is B's, the sample is no core
                out.append((quoted(x[0]), False))
                continue
            if q is not None:
                k = on_core(tn[1])
                out.append((q, k is True))
                if k is None:
                    todo.append(tn[1])
                continue
        if hn == 7:
            hh = NODES[tn[0]]
            if type(hh) is tuple and quoted(hh[0]) is not None and hh[1] == ZERO1 \
                    and on_core(tn[1]) is True:
                out.append((quoted(hh[0]), True))
                continue
        if hn in (2, 5, 7, 8, 12):
            todo += [tn[1], tn[0]]
        elif hn in (3, 4):
            todo.append(t)
        elif hn == 6:
            m = NODES[tn[1]]
            if type(m) is tuple:
                todo += [m[1], m[0]]
            todo.append(tn[0])
        elif hn == 9:
            todo.append(tn[1])
        elif hn in (10, 11):
            todo.append(tn[1])
            hv = NODES[tn[0]]
            if type(hv) is tuple:
                todo.append(hv[1])
    return out


KICKED = ('brhp', 'brkt')


def match_inner(cands, cores):
    """pair the inner cores [(path, kind, axes)] of one arm, in their order,
    with the batteries `cands` of nock_cores: in order first, then any unused
    one; a battery must have the core's arms at exactly its axes, and be
    kicked at once iff the rune kicks (|-, |^)"""
    used, res, pos = set(), {}, 0
    for p, kind, axes in cores:
        ok = lambda j: j not in used and cands[j][1] == (kind in KICKED) and covers(cands[j][0], axes)
        j = next((j for j in range(pos, len(cands)) if ok(j)), None)
        if j is None:
            j = next((j for j in range(len(cands)) if ok(j)), None)
        else:
            pos = j + 1
        if j is not None:
            used.add(j)
            res[p] = cands[j][0]
    return res


class TooLong(Exception):
    pass


def nock_lim(s, f, limit=100000):
    """*[s f] by proofs/generated/tools/nouns.py, abandoned after `limit` steps"""
    real = N.nock
    count = [0]

    def lim(s, f):
        count[0] += 1
        if count[0] > limit:
            raise TooLong()
        return real(s, f)
    # nouns.nock calls itself through the module global: count those calls
    N.nock = lim
    try:
        return real(s, f)
    finally:
        N.nock = real


def parent(path):
    return path.rsplit('/', 1)[0] if '/' in path else None


def locate(tab, core):
    """(bat, arm, core_noun, bad): core path -> battery id, arm path ->
    formula id, spine path -> core id, and the paths that could not be
    located with the reason"""
    cores, arms = tab['cores'], tab['arms']
    by_core = {}
    for p, a in arms.items():
        by_core.setdefault(parent(p), []).append(p)
    bat, arm, cnoun, bad, inner_bat = {}, {}, {}, {}, {}
    order = sorted(cores, key=lambda p: (p.count('/'), p))
    for p in order:
        c = cores[p]
        axes = [arms[a]['bax'] for a in by_core.get(p, [])]
        if c['abs'] is not None:
            cn = slot_or_none(c['abs'], core)
            if cn is None or type(NODES[cn]) is int:
                bad[p] = 'no core at abs'
                continue
            cnoun[p] = cn
            b = head(cn)
        elif '/^' in p.rsplit('/', 1)[-1] or p.rsplit('/', 1)[-1].startswith('^'):
            # an inner core `<arm>/^k`: paired with the batteries the arm's formula builds
            if p not in inner_bat:
                a = parent(p)
                if a not in arm:
                    bad[p] = 'arm not located'
                    continue
                sib = sorted((q for q in cores if parent(q) == a and q.rsplit('/', 1)[-1].startswith('^')),
                             key=lambda q: int(q.rsplit('^', 1)[1]))
                inner_bat.update(match_inner(nock_cores(arm[a]), [
                    (q, cores[q]['kind'], [arms[x]['bax'] for x in by_core.get(q, [])]) for q in sib]))
                for q in sib:
                    inner_bat.setdefault(q, None)
            b = inner_bat[p]
            if b is None:
                bad[p] = 'no battery of that shape in the arm'
                continue
        else:
            if p not in arm:
                bad[p] = 'arm not located'
                continue
            b = builder_battery(arm[p])
            q = parent(p)
            if b is None and q in cnoun:
                # an alias or a computed core: run the arm on its core
                try:
                    cn = nock_lim(cnoun[q], arm[p])
                    if type(NODES[cn]) is tuple:
                        b = head(cn)
                        cnoun[p] = cn
                except (TooLong, N.Crash, RecursionError, TypeError, AssertionError):
                    pass
            if b is None:
                bad[p] = 'no [[1 bat] 0 1] in the arm'
                continue
        if not covers(b, axes):
            bad[p] = 'battery shape differs from the table'
            continue
        bat[p] = b
        for a in by_core.get(p, []):
            arm[a] = N.slot(arms[a]['bax'], b)
            if p in cnoun:
                assert N.slot(arms[a]['cax'], cnoun[p]) == arm[a], a
    return bat, arm, cnoun, bad


DEF = re.compile(r'^(?:public )?def ([A-Za-z0-9_.]+) : Noun := (.*)$')
TOK = re.compile(r'\(|\)|[A-Za-z_][A-Za-z0-9_.]*|0x[0-9a-fA-F]+|[0-9]+')


def parse_defs(texts):
    """{name: body text} -> {name: noun id}, bodies of C, A, literals and
    names of other bodies; a body naming anything else is left out"""
    toks = {nm: TOK.findall(b) for nm, b in texts.items()}
    out = {}
    state = {}
    for start in toks:
        if start in out or start in state:
            continue
        stack = [start]
        while stack:
            nm = stack[-1]
            if nm in out:
                stack.pop()
                continue
            deps = [t for t in toks[nm] if t not in ('C', 'A', '(', ')') and not t[0].isdigit()]
            miss = [d for d in deps if d not in out]
            unk = [d for d in miss if d not in toks or state.get(d) == 'bad']
            if unk:
                state[nm] = 'bad'
                stack.pop()
                continue
            todo = [d for d in miss if state.get(d) != 'open']
            if todo and state.get(nm) != 'open':
                state[nm] = 'open'
                stack.extend(todo)
                continue
            if miss:            # a cycle or a bad dependency
                state[nm] = 'bad'
                stack.pop()
                continue
            out[nm] = build(toks[nm], out)
            stack.pop()
    return out


def build(ts, env):
    """the noun of the token list ts (prefix C/A with parentheses)"""
    pos = 0
    # iterative: a stack of pending C applications
    vals = []
    ops = []        # 'C' frames: [count of children wanted]

    def push(v):
        while True:
            if not ops:
                vals.append(v)
                return
            fr = ops[-1]
            fr.append(v)
            if len(fr) == 2:
                ops.pop()
                v = cell(fr[0], fr[1])
                continue
            return
    while pos < len(ts):
        t = ts[pos]
        pos += 1
        if t in ('(', ')'):
            continue
        if t == 'C':
            ops.append([])
        elif t == 'A':
            push(atom(int(ts[pos], 0)))
            pos += 1
        else:
            push(env[t])
    assert len(vals) == 1 and not ops, ts[:20]
    return vals[0]


def lean_names(pill_dir):
    """noun id -> sorted names, and name -> id, of a proofs/generated/Pill directory"""
    texts = {}
    for f in glob.glob(pill_dir + '/Nouns/*.lean') + glob.glob(pill_dir + '/Arm/*.lean'):
        for line in open(f):
            m = DEF.match(line)
            if m:
                texts[m.group(1)] = m.group(2)
    ids = parse_defs(texts)
    rev = {}
    for nm, i in ids.items():
        rev.setdefault(i, []).append(nm)
    for v in rev.values():
        v.sort(key=lambda s: (s.startswith('n') and s[1:2] in 'h0123456789', s))
    return rev, ids


HASHNAME = re.compile(r'\b(?:nh[0-9a-f]{12}|[a-z_]+\.h[0-9a-f]{12})\b')


def hand_names(root=FORM):
    """hash names that files outside proofs/generated/Pill mention (the Lean files and
    the scripts tools/**/*.py, but not tools/armtab): name -> files"""
    out = {}
    fs = glob.glob(root + '/proofs/**/*.lean', recursive=True) + \
        glob.glob(root + '/tools/**/*.py', recursive=True)
    for f in fs:
        if '/proofs/generated/Pill/' in f or '/proofs/generated/tools/pillarms/' in f:
            continue
        for m in HASHNAME.finditer(open(f).read()):
            out.setdefault(m.group(0), set()).add(os.path.relpath(f, root))
    return out


def parents_map(roots):
    """node -> [(parent, 2 or 3)] over the DAG below roots"""
    par = {}
    seen = set()
    todo = list(roots)
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        n = NODES[i]
        if type(n) is tuple:
            par.setdefault(n[0], []).append((i, 2))
            par.setdefault(n[1], []).append((i, 3))
            todo.append(n[0])
            todo.append(n[1])
    return par


def place(i, targets, par):
    """the nearest target above node i: (target, axis of i in it), by BFS
    up the parent map"""
    from collections import deque
    q = deque([(i, [])])
    seen = {i}
    while q:
        j, bits = q.popleft()
        if j in targets:
            ax = 1
            for b in reversed(bits):
                ax = 2 * ax + (b - 2)
            return j, ax
        for p, b in par.get(j, ()):
            if p not in seen:
                seen.add(p)
                q.append((p, bits + [b]))
    return None, None
