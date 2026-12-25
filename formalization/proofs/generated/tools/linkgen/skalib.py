"""skalib.py: the dump of skadump.sh as Python data.  usage: import skalib (a library; see dumpstat.py).

    load(jam_path, pill_path) -> Dump: root bell, code (bell id -> (nomm id, pure, total)), calls,
    and `names`: formula id -> armtab paths (the pill's arm formulas, located by pillarms/pilltab.py).
Nouns are the hash-consed ids of proofs/generated/tools/nouns.py (one table for the pill and the dump).
"""
import os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'pillarms'))
import nouns as N
from nouns import NODES, atom, cell, head, tail
import pilltab as T

MEAN = int.from_bytes(b'mean', 'little')
VOID = int.from_bytes(b'void', 'little')


def is_atom(i):
    return type(NODES[i]) is int


def tap_tree(t, out):
    """the nodes n of a treap [n l r] (a +map or +set), any order"""
    stack = [t]
    while stack:
        t = stack.pop()
        if is_atom(t):
            assert NODES[t] == 0
            continue
        out.append(head(t))
        stack.append(head(tail(t)))
        stack.append(tail(tail(t)))
    return out


def nomm_kids(n):
    """(tag, [sub-nomm ids], extra) of the nomm noun n: tag is 'cons', 0..12 or 'mean';
    extra: %0 axis, %1 noun id, %2 info (None | (bell id, key id or None); the third part `a` of
    `$info-2`, the sock of the callee's subject at the call site, is not returned: no check reads it), %10 axis,
    %11 (tag atom, dynamic?, body id), %mean (bell id, body id, k)"""
    h, t = NODES[n]
    if not is_atom(h):
        return 'cons', [h, t], None
    tag = NODES[h]
    if tag == 0:
        return 0, [], NODES[t]
    if tag == 1:
        return 1, [], t
    if tag == 2:
        p, r = NODES[t]; q, info = NODES[r]
        if is_atom(info):
            return 2, [p, q], None
        bk = tail(info); b, ka = NODES[bk]; k = head(ka)
        return 2, [p, q], (b, None if is_atom(k) else tail(k))
    if tag in (3, 4):
        return tag, [t], None
    if tag in (5, 7, 12):
        p, q = NODES[t]
        return tag, [p, q], None
    if tag == 6:
        p, r = NODES[t]; q, rr = NODES[r]
        return 6, [p, q, rr], None
    if tag == 10:
        pq, q = NODES[t]; ax, v = NODES[pq]
        return 10, [v, q], NODES[ax]
    if tag == 11:
        p, r = NODES[t]; q, body = NODES[r]
        if is_atom(p):
            return 11, [q], (NODES[p], False, body)
        return 11, [tail(p), q], (NODES[head(p)], True, body)
    if tag == MEAN:
        p, r = NODES[t]; b, r2 = NODES[r]; q, r3 = NODES[r2]; body, k = NODES[r3]
        return 'mean', [p, q], (b, body, None if is_atom(k) else tail(k))
    raise ValueError(('nomm tag', tag))


class Dump:
    pass


def load(jam_path, pill_path=None, names=True):
    d = Dump()
    root = N.cue(open(jam_path, 'rb').read())
    d.root = head(root)
    code_t, rest = NODES[tail(root)]
    calls_t, rest = NODES[rest]
    d.memo, d.vars = NODES[rest]
    d.code = {}
    for n in tap_tree(code_t, []):
        b, e = NODES[n]
        nm, pt = NODES[e]
        d.code[b] = (nm, NODES[head(pt)] == 0, NODES[tail(pt)] == 0)
    d.calls = {}
    for n in tap_tree(calls_t, []):
        b, s = NODES[n]
        d.calls[b] = tap_tree(s, [])
    d.names = {}
    if names:
        pill_path = pill_path or os.path.join(T.FORM, 'pill', 'steel.pill')
        d.pill = T.load_pill(pill_path)
        tab = T.load_table()
        bat, arm, cnoun, bad = T.locate(tab, d.pill['core'])
        d.arm = arm
        for p, f in arm.items():
            d.names.setdefault(f, []).append(p)
    return d


def bell_name(d, b):
    f = tail(b)
    ps = d.names.get(f)
    return sorted(ps, key=lambda p: (p.count('/'), len(p), p))[0] if ps else None
