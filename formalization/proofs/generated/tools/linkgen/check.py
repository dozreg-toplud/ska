#!/usr/bin/env python3
# usage: python3 proofs/generated/tools/linkgen/check.py DUMP.jam [--mode none|prod|prov] [--pill P] [--out OUT.pickle]
# Run it under a memory cap, for example `proofs/generated/tools/capped.sh 6G`.
"""check.py: the search for the certificates of a dumped analysis.  It makes the same walk as the Lean
check of proofs/Link/Checker and writes down, per bell, the rules that the walk used.

For every bell `[less fol]` of the dump with its nomm, walk the formula and the nomm together under
what the bell knows of the subject, choosing for each node the rule of `Annot`
(proofs/Sound/Analysis/NommSem.lean) that applies, and checking the rule's side conditions on knowledge `K`:

    K ::= any | atom n | lit id | cell K K | ax a        (ax a: the part at axis a of the bell's subject)

`ev` is the total evaluation (a fold, a dropped formula of a formula, a known condition): the
formula returns on every subject and its product is in the K it gives.  A direct call needs the
formula known and equal to the callee's, and the subject's K below the callee's sock; its product is
the callee's CLAIM (a K over the callee's subject), which is computed here as a least fixed point and
is checked again, not trusted, by the Lean side.

Modes: `none` (a call's product is unknown), `prod` (claims without provenance), `prov` (with `ax`).
Prints the bells that fail with the reason; --out writes the certificates, the claims and the
store ids that were taken apart (for firstfact.py).
"""
import sys, os, collections, pickle, threading, time
import skalib as L
from skalib import NODES, head, tail, is_atom, MEAN

sys.setrecursionlimit(1_000_000)
threading.stack_size(1 << 29)

ANY = ('any',)
VOID = ('void',)
BARE = int.from_bytes(b'bare', 'little')
MEMO = int.from_bytes(b'memo', 'little')


class Fail(Exception):
    pass


def fail(*a):
    raise Fail(a)


USED = set()        # ids of cells taken apart as knowledge (lit -> kids)
FUSED = set()       # ids of cells taken apart as formulas


def kref(i):
    return ('atom', NODES[i]) if is_atom(i) else ('lit', i)


def kids(i):
    USED.add(i)
    h, t = NODES[i]
    return kref(h), kref(t)


def mk_cell(a, b):
    if a is VOID or b is VOID:
        return VOID
    return ('cell', a, b)


def peg(a, b):
    # axis b within axis a
    n = b.bit_length() - 1
    return (a << n) | (b & ((1 << n) - 1))


CUR = [ANY]       # what the bell being checked knows of its subject (no `ax` in it)


def pure_slot(K, ax):
    """the part at axis ax of a K with no `ax` leaves; `any` where it does not know"""
    for bit in bin(ax)[3:]:
        t = K[0]
        if t == 'lit':
            K = kids(K[1])[1 if bit == '1' else 0]
        elif t == 'cell':
            K = K[2 if bit == '1' else 1]
        elif t == 'atom':
            return VOID
        else:
            return K
    return K


def res1(K):
    """head-resolve a provenance leaf by what the bell knows of that part of its subject"""
    if K[0] != 'ax':
        return K
    R = pure_slot(CUR[0], K[1])
    t = R[0]
    if t in ('atom', 'lit', 'void'):
        return R
    if t == 'cell':
        return ('cell', ('ax', 2 * K[1]), ('ax', 2 * K[1] + 1))
    return K


WIDEN = [int(os.environ.get('WIDEN', '4'))]   # how often a claim may change before it gives up its conditions
OCELL = [False]   # --ocell: join a provenance leaf with a cell as a conditional cell
LEAN = [False]    # --lean: exactly the operations of proofs/Link (the simple join, the simple `=`)


def k_definite(K):
    return res1(K)[0] in ('atom', 'lit', 'cell')


def mk_ocell(a, b):
    """a noun whose head, if it has one, is in a, and its tail in b; a cell once one of them is known to be there"""
    if a is VOID or b is VOID:
        return VOID
    if k_definite(a) or k_definite(b):
        return ('cell', a, b)
    if a is ANY and b is ANY:
        return ANY
    return ('ocell', a, b)


def k_split(K):
    """(head, tail, definite) of a K as a cell"""
    K = res1(K)
    t = K[0]
    if t == 'ocell':
        return K[1], K[2], False
    if t == 'when':
        # `K.parts store (.when i k)` of proofs/Link/Checker/Store.lean: conditional parts; never definite
        h, tl, _ = k_split(K[2])
        return mk_when(K[1], h), mk_when(K[1], tl), False
    if t == 'void':
        return VOID, VOID, True
    if t == 'any':
        return ANY, ANY, False
    if t == 'atom':
        return VOID, VOID, False
    if t == 'ax':
        return ('ax', 2 * K[1]), ('ax', 2 * K[1] + 1), False
    if t == 'lit':
        h, tl = kids(K[1])
        return h, tl, True
    return K[1], K[2], True


def k_slot2(K, ax):
    """(K', definite): the part at axis ax; definite: every noun of K has that axis"""
    definite = True
    for bit in bin(ax)[3:]:
        h, t, d = k_split(K)
        if h is VOID and t is VOID:
            return VOID, d
        definite = definite and d
        K = t if bit == '1' else h
    return K, definite


def k_edit(ax, val, tgt):
    """(K', definite): tgt with val at axis ax"""
    if ax == 1:
        return val, True
    bits = bin(ax)[3:]
    h, t, d = k_split(tgt)
    if h is VOID and t is VOID:
        return VOID, d
    sub = int('1' + bits[1:], 2)
    if bits[0] == '0':
        r, d2 = k_edit(sub, val, h)
        return mk_cell(r, t), d and d2
    r, d2 = k_edit(sub, val, t)
    return mk_cell(h, r), d and d2


# ---- the conditional knowledge `K.when i k` of proofs/Link/Checker/Store.lean ----
# ('when', n, k): if the part of the bell's subject at axis n is a cell, the noun is in k; no claim otherwise.
# Each function below is the Lean definition of the same name, line by line; the key is always a variable (an
# `ax` leaf that the bell's sock does not resolve).

def mk_when(n, k):
    """`Knowledge.mkWhen store i k`"""
    if k is VOID or k is ANY:
        return ANY
    R = res1(('ax', n))
    if R[0] in ('cell', 'lit'):
        return k
    return ('when', n, k)


def strip_when(n, K):
    """`Knowledge.strip store i k`: K read where the part n is a cell"""
    t = K[0]
    if t == 'when':
        return strip_when(n, K[2]) if K[1] == n else ('when', K[1], strip_when(n, K[2]))
    if t == 'cell':
        return ('cell', strip_when(n, K[1]), strip_when(n, K[2]))
    if t == 'ax' and K[1] == n:
        return ('cell', ('ax', 2 * n), ('ax', 2 * n + 1))
    return K


def mk_when_s(n, k):
    """`Knowledge.mkWhenS store i k`"""
    return mk_when(n, strip_when(n, k))


def cell_at(S, ax):
    """`Knowledge.cellAt store p S`: every noun of S has a cell at the axis"""
    R, d = k_slot2(S, ax)
    if not d or R is VOID:
        return False
    R = res1(R)
    if R[0] == 'lit':
        kids(R[1])
    return R[0] in ('cell', 'lit')


def strip_v(K):
    """a claim that gives up its conditions (the widening of the fixed point; a rule of this script only)"""
    t = K[0]
    if t == 'when':
        return ANY
    if t == 'cell':
        return ('cell', strip_v(K[1]), strip_v(K[2]))
    return K


def has_when(K):
    return K[0] == 'when' or (K[0] == 'cell' and (has_when(K[1]) or has_when(K[2])))


def k_is_ref(K, r):
    """`Knowledge.isRef store k r` for r a K leaf: ('atom', n), ('lit', i) or a variable ('ax', n)"""
    t = K[0]
    if t == 'void':
        return True
    if t in ('atom', 'lit', 'ax'):
        return K == r
    if t == 'cell' and r[0] == 'lit':
        h, tl = kids(r[1])
        return k_is_ref(K[1], h) and k_is_ref(K[2], tl)
    return False


def k_le_lean(a, b):
    """`Knowledge.le store a b`, for the claim of a row (the mirror of what `rowOK` asks of the walk's product)"""
    if b is ANY or a is VOID:
        return True
    tb = b[0]
    if tb == 'void':
        return False
    if tb in ('atom', 'lit', 'ax'):
        return k_is_ref(a, b)
    if tb == 'cell':
        ta = a[0]
        if ta == 'cell':
            return k_le_lean(a[1], b[1]) and k_le_lean(a[2], b[2])
        if ta == 'lit':
            h, tl = kids(a[1])
            return k_le_lean(h, b[1]) and k_le_lean(tl, b[2])
        return False
    if tb == 'when':
        return k_le_lean(strip_when(b[1], a), b[2])
    return False


def k_join_lit(r, K):
    """`Knowledge.joinL store r k` of proofs/Link/Checker/Store.lean: r is a noun of the store (an atom or a literal) or a variable"""
    if K is VOID:
        return r
    K = res1(K)
    t = K[0]
    if t in ('atom', 'lit', 'ax'):
        return K if K == r else ANY
    if t == 'cell':
        if r[0] == 'lit':
            h, tl = kids(r[1])
            return mk_cell(k_join_lit(h, K[1]), k_join_lit(tl, K[2]))
        if r[0] == 'ax':
            n = r[1]
            return mk_when_s(n, mk_cell(k_join_lit(('ax', 2 * n), K[1]), k_join_lit(('ax', 2 * n + 1), K[2])))
        return ANY
    if t == 'when':
        return mk_when_s(K[1], k_join_lit(r, K[2]))
    return ANY


def k_join(a, b):
    if a is VOID:
        return b
    if LEAN[0]:
        # `K.join store` of proofs/Link/Checker/Store.lean, by the first argument
        a = res1(a)
        ta = a[0]
        if ta == 'any':
            return ANY
        if ta in ('atom', 'lit', 'ax'):
            return k_join_lit(a, b)
        if b is VOID:
            return a
        if ta == 'when':
            return mk_when_s(a[1], k_join(a[2], b))
        b = res1(b)
        tb = b[0]
        if tb == 'cell':
            return mk_cell(k_join(a[1], b[1]), k_join(a[2], b[2]))
        if tb in ('lit', 'ax'):
            return k_join_lit(b, a)
        if tb == 'when':
            kk = res1(b[2])
            if kk[0] == 'cell':
                p = (kk[1], kk[2])
            elif kk[0] == 'lit':
                p = kids(kk[1])
            else:
                return ANY
            return mk_when_s(b[1], mk_cell(k_join(a[1], p[0]), k_join(a[2], p[1])))
        return ANY
    if b is VOID:
        return a
    if a == b:
        return a
    a, b = res1(a), res1(b)
    if a == b:
        return a
    ta, tb = a[0], b[0]
    if ta == 'cell' and tb == 'cell':
        return mk_cell(k_join(a[1], b[1]), k_join(a[2], b[2]))
    if ta == 'cell' and tb == 'lit':
        h, t = kids(b[1])
        return mk_cell(k_join(a[1], h), k_join(a[2], t))
    if ta == 'lit' and tb == 'cell':
        h, t = kids(a[1])
        return mk_cell(k_join(h, b[1]), k_join(t, b[2]))
    if OCELL[0] and ta in ('cell', 'ocell', 'ax') and tb in ('cell', 'ocell', 'ax') and (ta != 'ax' or tb != 'ax'):
        ah, at, _ = k_split(a); bh, bt, _ = k_split(b)
        return mk_ocell(k_join(ah, bh), k_join(at, bt))
    return ANY


def k_le(a, b):
    """every noun of a is a noun of b (sufficient test); b has no `ax`"""
    if b[0] == 'any' or a is VOID:
        return True
    a = res1(a)
    if a == b:
        return True
    ta, tb = a[0], b[0]
    if tb == 'cell':
        if ta == 'cell':
            return k_le(a[1], b[1]) and k_le(a[2], b[2])
        if ta == 'lit':
            h, t = kids(a[1])
            return k_le(h, b[1]) and k_le(t, b[2])
        return False
    if tb == 'lit':
        if ta == 'cell':
            h, t = kids(b[1])
            return k_le(a[1], h) and k_le(a[2], t)
        return False
    return False


def k_subst(K, S):
    """the claim K of a callee, over the knowledge S of its subject"""
    t = K[0]
    if t == 'ax':
        return k_slot2(S, K[1])[0]
    if t == 'cell':
        return mk_cell(k_subst(K[1], S), k_subst(K[2], S))
    if t == 'ocell':
        return mk_ocell(k_subst(K[1], S), k_subst(K[2], S))
    if t == 'when':
        # `K.subst store base S (.when i k)` of proofs/Link/Checker/Vars.lean
        if S is VOID:
            return VOID
        n = K[1]
        if cell_at(S, n):
            return k_subst(K[2], S)
        P = res1(k_slot2(S, n)[0])
        if P is VOID or P[0] not in ('ax', 'when'):
            return ANY
        m = P[1]
        S2 = strip_when(m, S)
        if cell_at(S2, n):
            return mk_when_s(m, k_subst(K[2], S2))
        return ANY
    return K


def k_eq_noun(K, v):
    """K is exactly the noun v"""
    K = res1(K)
    t = K[0]
    if t == 'void':
        return True
    if t == 'atom':
        return is_atom(v) and NODES[v] == K[1]
    if t == 'lit':
        return K[1] == v
    if t == 'cell':
        if is_atom(v):
            return False
        USED.add(v)
        return k_eq_noun(K[1], head(v)) and k_eq_noun(K[2], tail(v))
    return False


def k_known(K):
    K = res1(K)
    t = K[0]
    return t in ('atom', 'lit') or (t == 'cell' and k_known(K[1]) and k_known(K[2]))


def k_cmp(a, b):
    """for two known Ks: True equal, False different, None undecided"""
    a, b = res1(a), res1(b)
    ta, tb = a[0], b[0]
    if ta == 'atom' and tb == 'atom':
        return a[1] == b[1]
    if ta == 'atom' or tb == 'atom':
        return False
    if a == b:
        return True
    ah, at, _ = k_split(a)
    bh, bt, _ = k_split(b)
    x = k_cmp(ah, bh)
    if x is False:
        return False
    y = k_cmp(at, bt)
    if y is False:
        return False
    return True if (x and y) else None


def strip_ax(K):
    t = K[0]
    if t == 'ax':
        return ANY
    if t == 'cell':
        return ('cell', strip_ax(K[1]), strip_ax(K[2]))
    return K


def sock_k(s):
    """the K of a sock noun [cape data]"""
    if is_atom(s):
        return VOID
    def go(c, d):
        if is_atom(c):
            return kref(d) if NODES[c] == 0 else ANY
        if is_atom(d):
            return ANY          # not normal; knows nothing we can use
        a, b = go(head(c), head(d)), go(tail(c), tail(d))
        if a is ANY and b is ANY and cape_no(c):
            return ANY
        return ('cell', a, b)
    return go(head(s), tail(s))


def cape_no(c):
    if is_atom(c):
        return NODES[c] == 1
    return cape_no(head(c)) and cape_no(tail(c))


def add_prov(K, ax=1):
    t = K[0]
    if t == 'any':
        return ('ax', ax)
    if t == 'cell':
        return ('cell', add_prov(K[1], 2 * ax), add_prov(K[2], 2 * ax + 1))
    return K


def norm_ax(K):
    """a product in the form of the Lean walk (`K.seed`): a provenance leaf stays only where the bell's sock
    (CUR) knows nothing; where it knows a cell the leaf is that cell of leaves, where it knows a noun, the noun"""
    t = K[0]
    if t == 'ax':
        R = res1(K)
        if R[0] == 'cell':
            return mk_cell(norm_ax(R[1]), norm_ax(R[2]))
        return R
    if t == 'cell':
        return mk_cell(norm_ax(K[1]), norm_ax(K[2]))
    if t == 'when':
        return mk_when(K[1], norm_ax(K[2]))
    return K


def fparts(f, n):
    """the n parts of the formula noun f as a right-nested tuple, or None"""
    FUSED.add(f)
    out = []
    for _ in range(n - 1):
        if is_atom(f):
            return None
        FUSED.add(f)
        out.append(head(f)); f = tail(f)
    out.append(f)
    return out


class Checker:
    def __init__(self, d, mode):
        self.d = d
        self.mode = mode
        self.less = {b: sock_k(head(b)) for b in d.code}
        self.claim = {b: VOID for b in d.code}
        self.stats = collections.Counter()

    # ---- total evaluation ----
    def ev(self, K, f, fuel=12):
        if K is VOID:
            return VOID
        if fuel == 0 or is_atom(f):
            return None
        FUSED.add(f)
        h, t = NODES[f]
        if not is_atom(h):
            a = self.ev(K, h, fuel); b = self.ev(K, t, fuel)
            return None if a is None or b is None else mk_cell(a, b)
        op = NODES[h]
        if op == 0:
            if not is_atom(t) or NODES[t] == 0:
                return None
            R, d = k_slot2(K, NODES[t])
            return R if d else None
        if op == 1:
            return kref(t)
        if op == 2:
            p = fparts(t, 2)
            if not p:
                return None
            S = self.ev(K, p[0], fuel); G = self.ev(K, p[1], fuel)
            if S is None or G is None:
                return None
            if S is VOID or G is VOID:
                return VOID
            G = res1(G)
            if G[0] != 'lit':
                return None
            return self.ev(S, G[1], fuel - 1)
        if op == 3:
            R = self.ev(K, t, fuel)
            if R is None:
                return None
            R = res1(R)
            if R is VOID:
                return VOID
            if R[0] == 'lit':
                kids(R[1])
            return ('atom', 0) if R[0] in ('lit', 'cell') else ('atom', 1) if R[0] == 'atom' else ANY
        if op == 4:
            R = self.ev(K, t, fuel)
            if R is None:
                return None
            R = res1(R)
            if R is VOID:
                return VOID
            return ('atom', R[1] + 1) if R[0] == 'atom' else None
        if op == 5:
            p = fparts(t, 2)
            if not p:
                return None
            A = self.ev(K, p[0], fuel); B = self.ev(K, p[1], fuel)
            if A is None or B is None:
                return None
            if A is VOID or B is VOID:
                return VOID
            if LEAN[0]:
                A, B = res1(A), res1(B)
                ta, tb = A[0], B[0]
                for X in (A, B):
                    if X[0] == 'lit':
                        kids(X[1])
                if ta == 'atom' and tb == 'atom':
                    return ('atom', 0 if A[1] == B[1] else 1)
                if ta == 'lit' and tb == 'lit':
                    return ('atom', 0) if A[1] == B[1] else ANY
                if (ta == 'atom' and tb in ('lit', 'cell')) or (tb == 'atom' and ta in ('lit', 'cell')):
                    return ('atom', 1)
                # `K.eqK store`: a literal of the store against a built cell that is exactly that noun (`K.isRef`)
                if ta == 'lit' and tb == 'cell':
                    return ('atom', 0) if k_eq_noun(B, A[1]) else ANY
                if ta == 'cell' and tb == 'lit':
                    return ('atom', 0) if k_eq_noun(A, B[1]) else ANY
                return ANY
            if k_known(A) and k_known(B):
                c = k_cmp(A, B)
                if c is not None:
                    return ('atom', 0 if c else 1)
            return ANY
        if op == 6:
            p = fparts(t, 3)
            if not p:
                return None
            C = self.ev(K, p[0], fuel)
            if C is None:
                return None
            C = res1(C)
            if C is VOID:
                return VOID
            if C == ('atom', 0):
                return self.ev(K, p[1], fuel)
            if C == ('atom', 1):
                return self.ev(K, p[2], fuel)
            return None
        if op == 7:
            p = fparts(t, 2)
            if not p:
                return None
            S = self.ev(K, p[0], fuel)
            return None if S is None else self.ev(S, p[1], fuel)
        if op == 8:
            p = fparts(t, 2)
            if not p:
                return None
            S = self.ev(K, p[0], fuel)
            return None if S is None else self.ev(mk_cell(S, K), p[1], fuel)
        if op == 9:
            p = fparts(t, 2)
            if not p or not is_atom(p[0]) or NODES[p[0]] == 0:
                return None
            S = self.ev(K, p[1], fuel)
            if S is None:
                return None
            if S is VOID:
                return VOID
            G, d = k_slot2(S, NODES[p[0]])
            G = res1(G)
            if not d or G[0] != 'lit':
                return None
            return self.ev(S, G[1], fuel - 1)
        if op == 10:
            p = fparts(t, 2)
            if not p or is_atom(p[0]) or not is_atom(head(p[0])) or NODES[head(p[0])] == 0:
                return None
            FUSED.add(p[0])
            T = self.ev(K, p[1], fuel); V = self.ev(K, tail(p[0]), fuel)
            if T is None or V is None:
                return None
            R, d = k_edit(NODES[head(p[0])], V, T)
            return R if d else None
        if op == 11:
            p = fparts(t, 2)
            if not p:
                return None
            if is_atom(p[0]):
                return self.ev(K, p[1], fuel)
            FUSED.add(p[0])
            if LEAN[0] and not is_atom(head(p[0])):
                return None
            C = self.ev(K, tail(p[0]), fuel)
            if C is None:
                return None
            if C is VOID:
                return VOID
            return self.ev(K, p[1], fuel)
        return None

    # ---- the guided check ----
    def call(self, j, S):
        """the product of a direct call of bell j on the subject knowledge S"""
        if self.mode == 'none':
            return ANY
        c = self.claim[j]
        return k_subst(c, S)

    def direct(self, j, S, G, what):
        if not (S is VOID or G is VOID):
            if not k_eq_noun(G, tail(j)):
                fail(what, 'formula not known to be the callee\'s', G[0])
            if not k_le(S, self.less[j]):
                fail(what, 'subject does not fit the callee')
        return VOID if (S is VOID or G is VOID) else self.call(j, S)

    def chk(self, K, f, n):
        """(R, cert) or Fail"""
        if K is VOID:
            # no subject reaches this node (so far): nothing to check, no certificate yet
            self.unreached += 1
            return VOID, ('unreached',)
        tag, ks, ex = L.nomm_kids(n)
        self.stats['nodes'] += 1
        if tag == 1:
            v = ex
            if not is_atom(f) and is_atom(head(f)) and NODES[head(f)] == 1 and tail(f) == v:
                FUSED.add(f)
                return kref(v), ('lit',)
            R = self.ev(K, f)
            if R is None:
                fail('fold', 'ev fails')
            if not k_eq_noun(R, v):
                fail('fold', 'value differs')
            self.stats['fold'] += 1
            return (VOID if R is VOID else kref(v)), ('fold', v)
        if is_atom(f):
            if tag == 0 and ex == 0:
                return VOID, ('crash',)
            fail('atom formula', tag)
        FUSED.add(f)
        h, t = NODES[f]
        if not is_atom(h):
            if tag != 'cons':
                fail('cons', tag)
            a, ca = self.chk(K, h, ks[0]); b, cb = self.chk(K, t, ks[1])
            return mk_cell(a, b), ('cons', ca, cb)
        op = NODES[h]
        if op == 0:
            if not is_atom(t):
                fail('bad %0')
            if tag != 0 or ex != NODES[t]:
                fail('%0', tag)
            if ex == 0:
                return VOID, ('n0',)
            return k_slot2(K, ex)[0], ('n0',)
        if op == 1:
            fail('%1', tag)
        if op == 2:
            p = fparts(t, 2)
            if not p or is_atom(p[0]):
                fail('bad %2')
            b, c = p
            if tag == 2:
                S, cp = self.chk(K, b, ks[0]); G, cq = self.chk(K, c, ks[1])
                if ex is None:
                    return ANY, ('indirect', cp, cq)
                R = self.direct(ex[0], S, G, '%2')
                return R, ('direct', cp, cq, ex[0], ex[1])
            if tag == 7:
                S, cp = self.chk(K, b, ks[0])
                G = self.ev(K, c)
                if G is None:
                    fail('inline', 'formula of the formula: ev fails')
                if G is VOID or S is VOID:
                    self.unreached += 1
                    return VOID, ('unreached',)
                G = res1(G)
                if G[0] != 'lit':
                    fail('inline', 'formula not a known cell', G[0])
                R, cq = self.chk(S, G[1], ks[1])
                self.stats['inline'] += 1
                return R, ('inline', cp, G[1], cq)
            fail('%2', tag)
        if op in (3, 4):
            if tag != op:
                fail('%' + str(op), tag)
            R, cp = self.chk(K, t, ks[0])
            return (VOID if R is VOID else ANY), ('n%d' % op, cp)
        if op in (5, 12):
            p = fparts(t, 2)
            if not p:
                fail('bad %5')
            if tag != op:
                fail('%' + str(op), tag)
            A, cp = self.chk(K, p[0], ks[0]); B, cq = self.chk(K, p[1], ks[1])
            return (VOID if (A is VOID or B is VOID) else ANY), ('n%d' % op, cp, cq)
        if op == 6:
            p = fparts(t, 3)
            if not p:
                fail('bad %6')
            if tag == 6:
                keep = (set(USED), set(FUSED))
                try:
                    C, cp = self.chk(K, p[0], ks[0])
                    if C is VOID:
                        self.unreached += 1
                        return VOID, ('unreached',)
                    C1 = res1(C)
                    A, cq = self.chk(K, p[1], ks[1]); B, cr = self.chk(K, p[2], ks[2])
                    # a test known to be 0 or 1 (`K.pick6` of proofs/Link/Checker/Vars.lean): both branches
                    # are checked (`Annot.n6` asks for both), the product is the taken branch's
                    if LEAN[0] and C1 == ('atom', 0):
                        self.stats['n6k'] += 1
                        return A, ('n6', cp, cq, cr)
                    if LEAN[0] and C1 == ('atom', 1):
                        self.stats['n6k'] += 1
                        return B, ('n6', cp, cq, cr)
                    return k_join(A, B), ('n6', cp, cq, cr)
                except Fail as e:
                    first = e
                    self.stats['six-backtrack'] += 1
            else:
                first = None
            C = self.ev(K, p[0])
            C = res1(C) if C is not None else None
            if C is VOID:
                self.unreached += 1
                return VOID, ('unreached',)
            if C == ('atom', 0):
                R, c = self.chk(K, p[1], n)
                self.stats['six0'] += 1
                return R, ('six0', c)
            if C == ('atom', 1):
                R, c = self.chk(K, p[2], n)
                self.stats['six1'] += 1
                return R, ('six1', c)
            if first is not None:
                raise first
            fail('%6', tag, 'condition not folded', C)
        if op == 7:
            p = fparts(t, 2)
            if not p:
                fail('bad %7')
            if tag != 7:
                fail('%7', tag)
            S, cp = self.chk(K, p[0], ks[0])
            R, cq = self.chk(S, p[1], ks[1])
            return R, ('n7', cp, cq)
        if op == 8:
            p = fparts(t, 2)
            if not p:
                fail('bad %8')
            if tag != 7:
                fail('%8', tag)
            t2, k2, e2 = L.nomm_kids(ks[0])
            if t2 == 'cons':
                S, cp = self.chk(K, p[0], k2[0])
                r_tag, _, r_ex = L.nomm_kids(k2[1])
                if r_tag == 0 and r_ex == 1:
                    cr = ('n0',)
                elif r_tag == 1 and k_eq_noun(K, r_ex) and K is not VOID:
                    cr = ('fold', r_ex)
                elif K is VOID and r_tag == 1:
                    cr = ('fold', r_ex)
                else:
                    fail('%8', 'pushed subject', r_tag)
                R, cq = self.chk(mk_cell(S, K), p[1], ks[1])
                return R, ('n8g', cp, cr, cq)
            if t2 == 1:
                Y = self.ev(K, p[0])
                if Y is None:
                    fail('%8 literal', 'ev fails')
                S = mk_cell(Y, K)
                if not k_eq_noun(S, e2):
                    fail('%8 literal', 'value differs')
                self.stats['n8l'] += 1
                R, cq = self.chk(S, p[1], ks[1])
                return R, ('n8l', e2, cq)
            fail('%8', 'push', t2)
        if op == 9:
            p = fparts(t, 2)
            if not p or not is_atom(p[0]):
                fail('bad %9')
            ax = NODES[p[0]]
            if tag != 7:
                fail('%9', tag)
            S, cq = self.chk(K, p[1], ks[0])
            R, cr = self.chk_call(S, ('slot', ax), ks[1])
            return R, ('n9', cq, cr)
        if op == 10:
            p = fparts(t, 2)
            if not p or is_atom(p[0]) or not is_atom(head(p[0])):
                fail('bad %10')
            FUSED.add(p[0])
            ax = NODES[head(p[0])]
            if ax == 0:
                if tag == 0 and ex == 0:
                    return VOID, ('crash',)
                fail('%10 at 0')
            if tag != 10 or ex != ax:
                fail('%10', tag)
            V, cp = self.chk(K, tail(p[0]), ks[0]); T, cq = self.chk(K, p[1], ks[1])
            return k_edit(ax, V, T)[0], ('n10', cp, cq)
        if op == 11:
            p = fparts(t, 2)
            if not p:
                fail('bad %11')
            hint, nx = p
            if is_atom(hint):
                if NODES[hint] == BARE:
                    if tag != 2 or ex is not None:
                        fail('%bare', tag)
                    # the indirect call of the HINTED formula `nx`, without the hint
                    tp, _, ep = L.nomm_kids(ks[0]); tq, _, eq = L.nomm_kids(ks[1])
                    if tq != 1 or eq != nx:
                        fail('%bare', 'formula')
                    if tp == 0 and ep == 1:
                        return ANY, ('bare',)
                    if tp == 1 and k_eq_noun(K, ep):
                        return ANY, ('bareLit', ep)
                    fail('%bare', 'subject', tp)
                if tag != 11 or ex[1] or ex[0] != NODES[hint] or ex[2] != nx:
                    fail('%11 static', tag)
                R, cq = self.chk(K, nx, ks[0])
                return R, ('n11s', cq)
            FUSED.add(hint)
            htag, clue = NODES[hint]
            if tag == 2 and is_atom(htag) and NODES[htag] == MEMO:
                C = self.ev(K, clue)
                if C is None:
                    fail('%memo', 'clue: ev fails')
                R, cr = self.chk_call(K, ('quote', nx), n)
                return R, ('memo', cr)
            if tag == 'mean':
                if not (is_atom(htag) and NODES[htag] == MEAN) or ex[1] != nx:
                    fail('%mean', 'shape')
                # the formula of the bell is a cell, taken apart by the store (`chk_mean_cell`, for `Annot.mean`)
                if is_atom(tail(ex[0])):
                    fail('%mean', 'the formula of the bell is an atom')
                FUSED.add(tail(ex[0]))
                S, cp = self.chk(K, clue, ks[0])
                # `Annot.mean`: the trap's product fits the bell's sock, and its head is the bell's formula
                if S is not VOID:
                    G, gdef = k_slot2(S, 2)
                    if not gdef or not k_eq_noun(G, tail(ex[0])):
                        fail('%mean', 'head of the trap is not known to be the bell\'s formula')
                    if not k_le(S, self.less[ex[0]]):
                        fail('%mean', 'the trap does not fit the bell')
                R, cq = self.chk(K, nx, ks[1])
                return R, ('mean', cp, ex[0], cq, ex[2])
            want = NODES[htag] if is_atom(htag) else 0
            if tag != 11 or not ex[1] or ex[0] != want or ex[2] != nx:
                fail('%11 dynamic', tag)
            C, cp = self.chk(K, clue, ks[0]); R, cq = self.chk(K, nx, ks[1])
            return (VOID if C is VOID else R), ('n11d' if is_atom(htag) else 'n11c', cp, cq)
        if tag == 0 and ex == 0:
            return VOID, ('crash',)
        fail('opcode', op, tag)

    def chk_call(self, S, fq, n):
        """the nomm n of the call `[2 [0 1] FQ]` on the subject knowledge S: FQ is `[0 ax]`
        (('slot', ax), from `[9 ax c]`) or `[1 g]` (('quote', g), from a %memo hint)"""
        if S is VOID:
            self.unreached += 1
            return VOID, ('unreached',)
        tag, ks, ex = L.nomm_kids(n)
        if fq[0] == 'slot':
            G, gdef = k_slot2(S, fq[1]) if fq[1] != 0 else (VOID, False)
        else:
            G, gdef = kref(fq[1]), True
        G = res1(G)
        if tag == 1:
            # the whole call folded: an inlined arm that is a constant
            if S is VOID:
                return VOID, ('cfold', ex)
            if not gdef or G[0] != 'lit':
                fail('call fold', 'formula unknown')
            R = self.ev(S, G[1], 11)
            if R is None:
                fail('call fold', 'ev fails')
            if not k_eq_noun(R, ex):
                fail('call fold', 'value differs')
            self.stats['cfold'] += 1
            return kref(ex), ('cfold', ex)

        def subj(m):
            t, _, e = L.nomm_kids(m)
            if t == 0 and e == 1:
                return ('n0',)
            if t == 1 and (S is VOID or k_eq_noun(S, e)):
                return ('fold', e)
            fail('call', 'subject nomm', t)

        def form(m):
            t, _, e = L.nomm_kids(m)
            if fq[0] == 'slot':
                if t == 0 and e == fq[1]:
                    return ('n0',)
                if t == 1 and (S is VOID or (gdef and k_eq_noun(G, e))):
                    return ('fold', e)
            else:
                if t == 1 and e == fq[1]:
                    return ('lit',)
            fail('call', 'formula nomm', t)

        if tag == 2:
            cp = subj(ks[0]); cq = form(ks[1])
            if ex is None:
                return ANY, ('cindirect', cp, cq)
            R = self.direct(ex[0], S, G, 'call')
            return R, ('cdirect', cp, cq, ex[0], ex[1])
        if tag == 7:
            cp = subj(ks[0])
            if S is VOID:
                fail('call inline', 'void')
            if not gdef or G[0] != 'lit':
                fail('call inline', 'formula unknown', G[0], gdef)
            R, cq = self.chk(S, G[1], ks[1])
            self.stats['inline'] += 1
            return R, ('cinline', cp, G[1], cq)
        fail('call', tag)

    def bell(self, b):
        self.unreached = 0
        CUR[0] = self.less[b]
        K = ('ax', 1) if self.mode == 'prov' else self.less[b]
        if LEAN[0] and self.mode == 'prov':
            # as the Lean walk: from the seeded sock (`K.seed`), a variable only where the sock knows nothing
            CUR[0] = ANY
            K = add_prov(self.less[b])
        if self.less[b] is VOID:
            K = VOID
        return self.chk(K, tail(b), self.d.code[b][0])


def sccs(d):
    """the strongly connected components of the call graph, callees first"""
    index = {}; low = {}; onst = set(); st = []; out = []; cnt = [0]
    def visit(v):
        work = [(v, iter(d.calls.get(v, ())))]
        index[v] = low[v] = cnt[0]; cnt[0] += 1; st.append(v); onst.add(v)
        while work:
            u, it = work[-1]
            for w in it:
                if w not in d.code:
                    continue
                if w not in index:
                    index[w] = low[w] = cnt[0]; cnt[0] += 1; st.append(w); onst.add(w)
                    work.append((w, iter(d.calls.get(w, ()))))
                    break
                if w in onst:
                    low[u] = min(low[u], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[u])
                if low[u] == index[u]:
                    comp = []
                    while True:
                        w = st.pop(); onst.discard(w); comp.append(w)
                        if w == u:
                            break
                    out.append(comp)
    for v in d.code:
        if v not in index:
            visit(v)
    return out


def run(d, mode, only=None):
    """the check of every bell of the dump (of the bells `only`, when given: the others are not walked and
    their claim is `any`); the claims are the least fixed point per component of the call graph"""
    t0 = time.time()
    ck = Checker(d, mode)
    comps = sccs(d)
    print('bells', len(d.code), 'sccs', len(comps), 'largest', max(len(c) for c in comps), 'mode', mode)
    bad = {}; certs = {}; passes = 0; unreached = {}; used = {}; widened = set()
    if only is not None:
        for b in d.code:
            if b not in only:
                ck.claim[b] = ANY
    for comp in comps:
        if only is not None:
            comp = [b for b in comp if b in only]
            if not comp:
                continue
        poisoned = set(); nch = {}
        while True:
            # the least fixed point of the claims of the component; a bell that fails keeps its
            # claim until the others settle, and only then is given up (its claim becomes `any`)
            while True:
                changed = False
                for b in comp:
                    if b in poisoned:
                        continue
                    passes += 1
                    USED.clear(); FUSED.clear()
                    try:
                        R, cert = ck.bell(b)
                        if LEAN[0] and mode == 'prov':
                            R = norm_ax(R)
                        bad.pop(b, None)
                    except Fail as e:
                        bad[b] = e.args[0]
                        certs[b] = None
                        continue
                    certs[b] = cert
                    used[b] = (set(USED), set(FUSED)); USED.clear(); FUSED.clear()
                    unreached[b] = ck.unreached
                    if mode == 'prod':
                        R = strip_ax(R)
                    new = k_join(ck.claim[b], R)
                    if new != ck.claim[b] and LEAN[0]:
                        # the widening (a rule of this script only: the kernel rechecks `r.le cl`): a claim
                        # that keeps changing gives up its conditions
                        nch[b] = nch.get(b, 0) + 1
                        if nch[b] > WIDEN[0]:
                            new = k_join(strip_v(ck.claim[b]), strip_v(new)); widened.add(b)
                    if new != ck.claim[b]:
                        ck.claim[b] = new
                        changed = True
                if not changed or mode == 'none':
                    break
            new_bad = [b for b in comp if b in bad and b not in poisoned]
            if not new_bad:
                break
            for b in new_bad:
                poisoned.add(b); ck.claim[b] = ANY
    print('bells with nodes that no subject reaches:', sum(1 for b in unreached if unreached[b] and b not in bad),
          [L.bell_name(d, b) for b in unreached if unreached[b] and b not in bad][:10])
    notle = []
    if LEAN[0] and mode == 'prov':
        # what `rowOK` of proofs/Link/Checker/Table.lean asks: the product of the walk, under the final claims, is
        # within the row's claim by `Knowledge.le`
        for b in d.code:
            if b in bad or (only is not None and b not in only) or certs.get(b) is None:
                continue
            keep = (set(USED), set(FUSED))
            try:
                R, _ = ck.bell(b)
                ok = k_le_lean(norm_ax(R), ck.claim[b])
            except Fail:
                ok = False
            used[b] = (used[b][0] | set(USED), used[b][1] | set(FUSED))
            USED.clear(); FUSED.clear()
            if not ok:
                notle.append(b)
        print('rows whose product is not within the claim by Knowledge.le:', len(notle), [L.bell_name(d, b) for b in notle][:12])
        print('widened bells', len(widened), '| claims that keep a condition', sum(1 for b in d.code if has_when(ck.claim[b])))
    for b in d.code:
        if ck.claim[b] is VOID:
            ck.stats['void claims'] += 1
    nwalked = len(d.code) if only is None else len(only)
    print('passes', passes, 'time %.1f s' % (time.time() - t0))
    print('ok', nwalked - len(bad), 'failed', len(bad))
    print('stats', dict(ck.stats))
    reasons = collections.Counter(str(r[:3]) for r in bad.values())
    for r, c in reasons.most_common(40):
        print('  %5d %s' % (c, r))
    for b, r in list(bad.items())[:60]:
        print('   FAIL', L.bell_name(d, b), r)
    return dict(certs=certs, claim=ck.claim, less=ck.less, used=used, bad=bad, mode=mode, unreached=unreached, notle=notle)


def main():
    args = sys.argv[1:]
    mode = 'prov'; pill = None; outp = None
    if '--mode' in args:
        mode = args[args.index('--mode') + 1]
    if '--pill' in args:
        pill = args[args.index('--pill') + 1]
    if '--ocell' in args:
        OCELL[0] = True
    if '--lean' in args:
        LEAN[0] = True
    if '--out' in args:
        outp = args[args.index('--out') + 1]
    d = L.load(args[0], pill)
    res = run(d, mode)
    if outp:
        pickle.dump(res, open(outp, 'wb'))


if __name__ == '__main__':
    t = threading.Thread(target=main)
    t.start(); t.join()
