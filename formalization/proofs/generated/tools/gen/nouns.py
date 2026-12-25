"""The pill's nouns as Python tuples, parsed from the generated Lean files of
proofs/generated/Pill (Nouns/*.lean, Arm/*.lean): ('A', n), ('C', h, t), ('R', name).
`slot`, `show`, `lean` (a noun as a Lean literal), `arms` (the arms of a
battery with their axes), `contains_atom`, `cord`.  Import it from a script
in this directory, and run that script under a memory cap (for example
`proofs/generated/tools/capped.sh 4G`).

Arms by Hoon path (proofs/generated/tools/pillarms/armtab.json and names.json):
`arm(P)` the formula of the arm P (`'s6/pass-bomb'`, `'s6/comp/$/leap'`),
`bat(Q)` the battery of the core Q (`'s6'`), `bax(P)` / `cax(P)` the arm's
axis in its battery / in its core, `armat(P, AX)` the noun at axis AX of the
arm's formula, `lax(P, 'cax')` the Lean name of that axis
(`armtab.«s6/pass-bomb».cax`, an abbrev of proofs/generated/Pill/Arms.lean).  A
script that names its arms this way follows the pill at a switch; the
paths it uses get their abbrevs because armlean.py reads them from the
scripts.  `expect(n, shape, what)` asserts the shape of a noun found at an
axis inside an arm (`'*'` any noun, an int that atom, a pair a cell), so
that a moved axis fails loudly instead of writing a wrong noun."""
import re, sys, glob, os, json
sys.setrecursionlimit(1000000)
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Pill')
defs = {}
pat = re.compile(r'^(?:public )?def ([A-Za-z0-9_.]+) : Noun := (.*)$')
for f in glob.glob(ROOT + '/Nouns/*.lean') + glob.glob(ROOT + '/Arm/*.lean'):
    for line in open(f):
        m = pat.match(line)
        if m:
            defs[m.group(1)] = m.group(2)
# the nouns by Hoon path of proofs/generated/Pill/Arms.lean (proofs/generated/tools/pillarms): `armtab.«s6».bat`,
# `armtab.«s6/hinted».arm`, ...; a body is a proofs/generated/Pill name or `((slot? AX NAME).getD (A 0))`
_pathpat = re.compile(r'^def («[^»]+»\.(?:bat|arm)) : Noun := (.*)$')
_slotpat = re.compile(r'^\(\(slot\? (\d+) ([A-Za-z0-9_.]+)\)\.getD \(A 0\)\)$')
if os.path.exists(ROOT + '/Arms.lean'):
    for line in open(ROOT + '/Arms.lean'):
        m = _pathpat.match(line)
        if m:
            defs['armtab.' + m.group(1)] = m.group(2)
tokre = re.compile(r'\(|\)|[A-Za-z_][A-Za-z0-9_.]*|0x[0-9a-fA-F]+|[0-9]+')
parsed = {}

def parse(text):
    toks = tokre.findall(text)
    pos = [0]
    def expr():
        t = toks[pos[0]]
        if t == '(':
            pos[0] += 1
            e = expr()
            assert toks[pos[0]] == ')'
            pos[0] += 1
            return e
        if t == 'C':
            pos[0] += 1
            a = expr(); b = expr()
            return ('C', a, b)
        if t == 'A':
            pos[0] += 1
            n = toks[pos[0]]; pos[0] += 1
            return ('A', int(n, 0))
        pos[0] += 1
        return ('R', t)
    return expr()

def get(name):
    if name not in parsed:
        m = _slotpat.match(defs[name])
        parsed[name] = slot(int(m.group(1)), ('R', m.group(2))) if m else parse(defs[name])
    return parsed[name]

def norm(n):
    while n[0] == 'R':
        n = get(n[1])
    return n

def slot(ax, n):
    bits = bin(ax)[3:]
    for b in bits:
        n = norm(n)
        if n[0] != 'C':
            return None
        n = n[1] if b == '0' else n[2]
    return n

def show(n, depth=0, maxd=400, names=True):
    if names and n[0] == 'R':
        return n[1]
    n = norm(n)
    if n[0] == 'A':
        v = n[1]
        return hex(v) if v > 9999 else str(v)
    if depth > maxd:
        return '...'
    # right-assoc list printing
    parts = []
    while n[0] == 'C' and len(parts) < 200:
        parts.append(show(n[1], depth + 1, maxd, names))
        n2 = n[2]
        if names and n2[0] == 'R':
            parts.append(n2[1]); return '[' + ' '.join(parts) + ']'
        n = norm(n2)
    parts.append(show(n, depth + 1, maxd, names))
    return '[' + ' '.join(parts) + ']'

def cord(s):
    return int.from_bytes(s.encode(), 'little')

def contains_atom(n, v, seen=None, depth=0):
    stack = [n]
    vis = set()
    while stack:
        x = stack.pop()
        if x[0] == 'R':
            if x[1] in vis: continue
            vis.add(x[1]); stack.append(get(x[1])); continue
        if x[0] == 'A':
            if x[1] == v: return True
            continue
        stack.append(x[1]); stack.append(x[2])
    return False

def arms(bat, ax=1):
    """yield (axis, formula) of arms in a battery"""
    n = norm(bat)
    if n[0] != 'C': return
    h = norm(n[1])
    if h[0] == 'A':
        yield (ax, bat); return
    yield from arms(n[1], 2 * ax)
    yield from arms(n[2], 2 * ax + 1)

def lean(n, sub=None):
    """Lean text; sub maps id-free subterm text to names (by structural equality)"""
    n = norm(n)
    if sub is not None:
        for nm, t in sub:
            if eqn(n, t): return nm
    if n[0] == 'A':
        v = n[1]
        return '(A %s)' % (hex(v) if v > 9999 else str(v))
    return '(C %s %s)' % (lean(n[1], sub), lean(n[2], sub))

def eqn(a, b):
    a = norm(a); b = norm(b)
    if a is b: return True
    if a[0] != b[0]: return False
    if a[0] == 'A': return a[1] == b[1]
    return eqn(a[1], b[1]) and eqn(a[2], b[2])


# ---- arms by Hoon path
_PA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pillarms')
_tabs = []


def _tab():
    if not _tabs:
        _tabs.append(json.load(open(os.path.join(_PA, 'armtab.json'))))
        _tabs.append(json.load(open(os.path.join(_PA, 'names.json'))))
    return _tabs


def _unalias(path):
    t = _tab()[0]
    h, _, r = path.partition('/')
    if h in t.get('alias', {}):
        return t['alias'][h] + ('/' + r if r else '')
    return path


def _named(e, kind, path):
    if e.get(kind):
        return ('R', e[kind][0])
    if 'in' not in e:
        raise KeyError('%s: no %s located in the pill' % (path, kind))
    nm, ax = e['in']
    n = slot(ax, ('R', nm))
    if n is None:
        raise KeyError('%s: axis %d of %s is not there' % (path, ax, nm))
    return n


def arm(path):
    """the formula of the arm at Hoon path `path`"""
    p = _unalias(path)
    return _named(_tab()[1]['arms'][p], 'arm', p)


def bat(path):
    """the battery of the core at Hoon path `path`"""
    p = _unalias(path)
    return _named(_tab()[1]['cores'][p], 'battery', p)


def bax(path):
    """the arm's axis in its battery"""
    return _tab()[0]['arms'][_unalias(path)]['bax']


def cax(path):
    """the arm's axis in its core (the `[9 cax ..]` of a caller)"""
    return _tab()[0]['arms'][_unalias(path)]['cax']


def armat(path, ax=1):
    """the noun at axis `ax` of the formula of the arm `path`"""
    n = slot(ax, arm(path))
    if n is None:
        raise KeyError('%s: no axis %d in the arm' % (path, ax))
    return n


def lax(path, kind='cax'):
    """the Lean name of the arm's axis: `armtab.«P».cax` or `.bax`"""
    assert kind in ('bax', 'cax')
    return 'armtab.«%s».%s' % (_unalias(path), kind)


def peg(a, b):
    """the axis `b` inside the axis `a`"""
    n = b.bit_length() - 1
    return (a << n) | (b - (1 << n))


def expect(n, shape, what=''):
    """assert that noun `n` has `shape`: '*' any, an int that atom, a tuple
    (head, tail) a cell; returns n"""
    def ok(x, s):
        if s == '*':
            return True
        x = norm(x)
        if isinstance(s, int):
            return x[0] == 'A' and x[1] == s
        return x[0] == 'C' and ok(x[1], s[0]) and ok(x[2], s[1])
    if n is None or not ok(n, shape):
        raise AssertionError('%s: not of the expected shape %r (the arm changed?)' % (what, shape))
    return n


def grab(n, shape, what=''):
    """match noun `n` against `shape` and return the named parts with their
    axes in `n`: {name: (noun, axis)}.  `shape`: '*' any noun, an int that
    atom, a str a part (the same name twice must be the same noun), a tuple
    a right-nested list of cells (`(8, 'b', 0, 1)` is `[8 b 0 1]`)."""
    got = {}
    def go(x, s, ax):
        if isinstance(s, tuple) and len(s) == 1:
            s = s[0]
        if s == '*':
            return True
        if isinstance(s, str):
            if s in got:
                return eqn(got[s][0], x)
            got[s] = (x, ax)
            return True
        x = norm(x)
        if isinstance(s, int):
            return x[0] == 'A' and x[1] == s
        return x[0] == 'C' and go(x[1], s[0], 2 * ax) and go(x[2], s[1:], 2 * ax + 1)
    if n is None or not go(n, shape, 1):
        raise AssertionError('%s: not of the expected shape (the arm changed?)' % what)
    return got


def cells(n):
    """the number of cells of a noun"""
    n = norm(n)
    return 0 if n[0] == 'A' else 1 + cells(n[1]) + cells(n[2])


def cut_text(roots, parts):
    """Lean text of a cut: `roots` [(name, lean_expr,
    noun, doc)] defined as the Lean expression, `parts` [(name, parent, axis,
    noun, doc)] each `(slot? axis parent).getD (A 0)`; then `name_eq` for
    every root and part, its noun written down to the parts cut out of it,
    by `kernel_rfl` (not for a root whose tuple has a fifth entry `False`)."""
    N = {r[0]: r[2] for r in roots if len(r) < 5 or r[4]}
    N.update({p[0]: p[3] for p in parts})
    par = {p[0]: p[1] for p in parts}
    lines = []
    for nm, ex, n, doc, *_ in roots:
        lines.append('/-- %s, %d cells. -/\ndef %s : Noun := %s' % (doc, cells(n), nm, ex))
    for nm, pa, ax, n, doc in parts:
        lines.append('/-- %s, %d cells: axis `%d` of `%s`. -/\ndef %s : Noun := (slot? %d %s).getD (A 0)'
                     % (doc, cells(n), ax, pa, nm, ax, pa))
    lines.append('')
    for nm in N:
        kids = [(k, N[k]) for k in N if par.get(k) == nm]
        lines.append('theorem %s_eq : %s = %s := by kernel_rfl' % (nm, nm, lean(N[nm], kids)))
    return '\n'.join(lines) + '\n'


class Cut:
    """The roots and parts of a cut by Hoon path: `root(nm, path, doc)`
    names an arm's formula, `cut(parent, pn, shape, docs, what)` the parts of `parent` (noun
    `pn`) that `shape` names (in the order of `docs`), `gate(parent, pn, bnm, doc)` the battery
    of a gate `[8 [1 bunt] [1 bat] 0 1]`; `text()` is `cut_text` of them."""

    def __init__(self):
        self.roots, self.parts = [], []

    def root(self, nm, path, doc, eq=True):
        n = arm(path)
        self.roots.append((nm, 'armtab.«%s».arm' % path, n, doc, eq))
        return n

    def cut(self, parent, pn, shape, docs, what):
        g = grab(pn, shape, what)
        for nm, doc in docs:
            n, ax = g[nm]
            self.parts.append((nm, parent, ax, n, doc))
        return {k: v[0] for k, v in g.items()}

    def gate(self, parent, pn, bnm, doc, bunt='*'):
        return self.cut(parent, pn, (8, (1, bunt), (1, bnm), 0, 1), [(bnm, doc)], parent)[bnm]

    def text(self):
        return cut_text(self.roots, self.parts)
