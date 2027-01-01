#!/usr/bin/env python3
# usage: python3 proofs/generated/tools/linkgen/firstfact.py DUMP.jam CHECK.pickle NAME --alone ARM... [--pill P] [--out DIR] [--fuel N]
# Run it under a memory cap, for example `proofs/generated/tools/capped.sh 6G`.
#   --links ARM..: FirstFact.lean also gets the first fact of the bells of ARM.. that are
#   checked rows of the table without being roots (the list ends at the next `--` option or at the end of the line)
#   --alone .. --shards NT NR: the alone table in shards (NT files of rows, NR files of row theorems), for a
#   table whose one module `Checked.lean` is too large for the kernel in one process (the trap of `+run`): see `write_wide`
"""firstfact.py: the Lean files of a checked table, from a dump and the certificates of
check.py (`--mode none --lean --out CHECK.pickle`).

  --alone ARM...   the bells of the arms with their certificates, and the bells they call as rows
                   without one (`link_run`: the row alone).

Writes DIR/NAME/Store.lean (the noun store), Table.lean (certificates and rows), Checked.lean (the tests,
by `kernel_rfl`) and prints the counts.  DIR is proofs/generated/Link by default.  The ids of the store
are the hash-consed ids of proofs/generated/tools/nouns.py renumbered in order, so the parts of a cell are below it.
"""
import sys, os, pickle, threading, collections
import skalib as L
from skalib import NODES, head, tail, is_atom
import pilltab as T

sys.setrecursionlimit(1_000_000)
threading.stack_size(1 << 29)

LIMIT = 160


class Gen:
    def __init__(self, d, ck, names):
        self.d = d; self.ck = ck
        self.need = set()           # NODES ids of cells that the store must hold
        self.index = {}             # bell -> row
        self.rows = []
        self.pillname = names       # NODES id -> Lean name of proofs/generated/Pill
        self.newid = None
        self.sizes = {}
        self.sized = []     # every term whose size is cached, KEPT ALIVE: the cache is keyed by `id`, and the id of a
                            # dead term is given to a new one, whose size would then be the stale one (the
                            # cuts of the shared pieces `nJ` of FirstFact.lean would move from run to run)
        self.defs = []
        self.cnt = collections.Counter()

    # ---- terms: a str, ('@r', i), ('@lit', i), ('@id', i), or (head, child...) ----
    def ref(self, i):
        if is_atom(i):
            return '(Ref.a %d)' % NODES[i]
        self.need.add(i)
        return ('@r', i)

    def key(self, k):
        return 'none' if k is None else ('some', self.ref(k))

    def row(self, b):
        if b not in self.index:
            self.index[b] = len(self.rows); self.rows.append(b)
        return str(self.index[b])

    def kterm(self, K):
        t = K[0]
        if t == 'any':
            return 'K.any'
        if t == 'atom':
            return ('K.atom', str(K[1]))
        if t == 'lit':
            self.need.add(K[1])
            return ('@lit', K[1])
        if t == 'cell':
            return ('K.cell', self.kterm(K[1]), self.kterm(K[2]))
        if t == 'ax':               # a claim's "the part of the subject at this axis"
            return ('@var', K[1])
        if t == 'void':
            return 'K.void'
        if t == 'when':             # a condition on a part of the subject being a cell
            return ('K.when', ('@varid', K[1]), self.kterm(K[2]))
        raise ValueError(('K', K))

    def ksock(self, K):
        """(cape, data) noun ids of a K, as `K.cape` and `K.data` of proofs/Link/Checker/Check.lean"""
        t = K[0]
        if t == 'any':
            return L.atom(1), L.atom(0)
        if t == 'atom':
            return L.atom(0), L.atom(K[1])
        if t == 'lit':
            return L.atom(0), K[1]
        a, b = self.ksock(K[1]), self.ksock(K[2])
        return L.cell(a[0], b[0]), L.cell(a[1], b[1])

    def conv(self, c, f):
        """the Lean `Cert` of the certificate c of check.py on the formula noun f"""
        self.cnt['cert nodes'] += 1
        t = c[0]
        self.cnt[t] += 1
        if t == 'fold':
            return ('Cert.fold', self.ref(c[1]))
        if t == 'bare':
            return ('Cert.bare', self.ref(f))
        h, tl = NODES[f]
        if t == 'cons':
            return ('Cert.cons', self.conv(c[1], h), self.conv(c[2], tl))
        if t == 'lit':
            return ('Cert.lit', self.ref(tl))
        if t == 'n0':
            return ('Cert.n0', str(NODES[tl]))
        if t in ('n3', 'n4'):
            return ('Cert.' + t, self.conv(c[1], tl))
        if t in ('indirect', 'n5', 'n7', 'n8g', 'direct'):
            b, cc = NODES[tl]
            if t == 'n8g':
                if c[2] != ('n0',):
                    raise ValueError('n8g with a folded subject')
                return ('Cert.n8', self.conv(c[1], b), self.conv(c[3], cc))
            if t == 'direct':
                return ('Cert.direct', self.conv(c[1], b), self.conv(c[2], cc), self.row(c[3]), self.key(c[4]))
            return ('Cert.' + t, self.conv(c[1], b), self.conv(c[2], cc))
        if t in ('n6', 'six0', 'six1'):
            b, cd = NODES[tl]; cc, dd = NODES[cd]
            if t == 'n6':
                return ('Cert.n6', self.conv(c[1], b), self.conv(c[2], cc), self.conv(c[3], dd))
            return ('Cert.' + t, self.conv(c[1], cc if t == 'six0' else dd))
        if t == 'n9':
            a, cc = NODES[tl]
            ax = NODES[a]
            q = self.conv(c[1], cc)
            r = c[2]
            self.cnt[r[0]] += 1
            if r[0] == 'cdirect':
                if r[1] == ('n0',) and r[2] == ('n0',):
                    return ('Cert.n9u', q, str(ax), self.row(r[3]), self.key(r[4]))
                if r[1] != ('n0',) or r[2][0] != 'fold':
                    raise ValueError(('cdirect', r[1], r[2][0]))
                return ('Cert.n9d', q, str(ax), self.row(r[3]), self.key(r[4]))
            if r[0] == 'cindirect':
                if r[1] != ('n0',) or r[2] != ('n0',):
                    raise ValueError(('cindirect', r[1], r[2]))
                return ('Cert.n9i', q, str(ax))
            if r[0] == 'cinline':
                if r[1] != ('n0',):
                    raise ValueError(('cinline', r[1]))
                self.need.add(r[2])
                return ('Cert.n9inl', q, str(ax), ('@id', r[2]), self.conv(r[3], r[2]))
            raise ValueError(('call', r[0]))
        if t == 'n10':
            av, tg = NODES[tl]; a, v = NODES[av]
            return ('Cert.n10', str(NODES[a]), self.conv(c[1], v), self.conv(c[2], tg))
        if t == 'n11s':
            hint, nx = NODES[tl]
            return ('Cert.n11s', str(NODES[hint]), self.conv(c[1], nx), self.ref(nx))
        if t in ('n11d', 'mean', 'memo'):
            hint, nx = NODES[tl]; tag, clue = NODES[hint]
            if t == 'n11d':
                return ('Cert.n11d', str(NODES[tag]), self.conv(c[1], clue), self.conv(c[2], nx), self.ref(nx))
            if t == 'mean':
                return ('Cert.mean', self.conv(c[1], clue), self.row(c[2]), self.conv(c[3], nx), self.ref(nx),
                        self.key(c[4]))
            r = c[1]
            if r[0] != 'cdirect' or r[1] != ('n0',) or r[2] != ('lit',):
                raise ValueError(('memo', r[:3]))
            return ('Cert.memo', self.row(r[3]), self.key(r[4]), self.ref(nx))
        raise ValueError(('certificate', t))

    # ---- rendering ----
    def size(self, t):
        if isinstance(t, str) or t[0][0] == '@':
            return 1
        s = self.sizes.get(id(t))
        if s is None:
            s = 1 + sum(self.size(x) for x in t[1:])
            self.sizes[id(t)] = s
            self.sized.append(t)
        return s

    def render(self, t):
        if isinstance(t, str):
            return t
        if t[0] == '@r':
            return '(Ref.r %d)' % self.newid[t[1]]
        if t[0] == '@lit':
            return '(K.lit %d)' % self.newid[t[1]]
        if t[0] == '@id':
            return '%d' % self.newid[t[1]]
        if t[0] == '@var':
            return '(K.lit (base + %d))' % t[1]
        if t[0] == '@varid':
            return '(base + %d)' % t[1]
        if t[0] == '@env':
            return '(store.env %d)' % self.newid[t[1]]
        return '(' + ' '.join([t[0]] + [self.render(x) for x in t[1:]]) + ')'

    def emit(self, t, typ, out, prefix, kw='noncomputable def'):
        """an expression for the term t, its large parts as definitions appended to out"""
        if isinstance(t, str) or t[0][0] == '@' or self.size(t) <= LIMIT:
            return self.render(t)
        parts = [t[0]]
        for x in t[1:]:
            if isinstance(x, str) or x[0][0] == '@' or self.size(x) <= LIMIT // 4:
                parts.append(self.render(x))
            else:
                parts.append(self.named(x, typ, out, prefix, kw))
        return '(' + ' '.join(parts) + ')'

    def named(self, t, typ, out, prefix, kw='noncomputable def'):
        body = self.emit(t, typ, out, prefix, kw)
        nm = '%s%d' % (prefix, len(out))
        # no compiled code (nothing evaluates the data but the kernel) and no info trees for the value; the text
        # of a nomm is left bare: secondfact.py reads it
        out.append('%s %s : %s := %s%s' % (kw, nm, typ, '' if typ == 'Nomm' else 'link_no_info% ', body))
        return nm

    def nomm_term(self, t, out, memo, bells):
        """the nomm of a `Cert` term, as `nommOf` of proofs/Link/Checker/Check.lean, the literals as nouns"""
        h = t[0]
        N = lambda x: self.nomm_term(x, out, memo, bells)

        def noun(r):
            return '(A %s)' % r[7:-1] if isinstance(r, str) else self.nexpr(r[1], out, memo)

        def body(r):
            return '(A %s)' % r[7:-1] if isinstance(r, str) else ('@env', r[1])

        def key(k):
            return 'none' if k == 'none' else ('some', noun(k[1]))

        def bell(j):
            bells.add(int(j))
            return '(bellAt store table %s)' % j

        def info(j, k):
            # `$info-2` is `[b k a]`; `nommOf` gives the sock `a` of the call site as unknown
            return ('some', ('Prod.mk', bell(j), ('Prod.mk', key(k), 'Sock.dunno')))
        if h in ('Cert.lit', 'Cert.fold'):
            return ('Nomm.n1', noun(t[1]))
        if h == 'Cert.n0':
            return ('Nomm.n0', t[1])
        if h == 'Cert.indirect':
            return ('Nomm.n2', N(t[1]), N(t[2]), 'none')
        if h == 'Cert.direct':
            return ('Nomm.n2', N(t[1]), N(t[2]), info(t[3], t[4]))
        if h in ('Cert.n3', 'Cert.n4'):
            return ('Nomm.' + h[5:], N(t[1]))
        if h in ('Cert.cons', 'Cert.n5', 'Cert.n7'):
            return ('Nomm.' + h[5:], N(t[1]), N(t[2]))
        if h == 'Cert.n6':
            return ('Nomm.n6', N(t[1]), N(t[2]), N(t[3]))
        if h in ('Cert.six0', 'Cert.six1'):
            return N(t[1])
        if h == 'Cert.n8':
            return ('Nomm.n7', ('Nomm.cons', N(t[1]), '(Nomm.n0 1)'), N(t[2]))
        if h == 'Cert.n9d':
            return ('Nomm.n7', N(t[1]), ('Nomm.n2', '(Nomm.n0 1)', ('Nomm.n1', '(bellAt store table %s).fol' % t[3]),
                                         info(t[3], t[4])))
        if h == 'Cert.n9u':
            return ('Nomm.n7', N(t[1]), ('Nomm.n2', '(Nomm.n0 1)', ('Nomm.n0', t[2]), info(t[3], t[4])))
        if h == 'Cert.n9i':
            return ('Nomm.n7', N(t[1]), ('Nomm.n2', '(Nomm.n0 1)', ('Nomm.n0', t[2]), 'none'))
        if h == 'Cert.n9inl':
            return ('Nomm.n7', N(t[1]), ('Nomm.n7', '(Nomm.n0 1)', N(t[4])))
        if h == 'Cert.n10':
            return ('Nomm.n10', t[1], N(t[2]), N(t[3]))
        if h == 'Cert.n11s':
            return ('Nomm.n11s', t[1], N(t[2]), body(t[3]))
        if h == 'Cert.n11d':
            return ('Nomm.n11d', t[1], N(t[2]), N(t[3]), body(t[4]))
        if h == 'Cert.mean':
            return ('Nomm.mean', N(t[1]), bell(t[2]), N(t[3]), body(t[4]), key(t[5]))
        if h == 'Cert.memo':
            return ('Nomm.n2', '(Nomm.n0 1)', ('Nomm.n1', noun(t[3])), info(t[1], t[2]))
        if h == 'Cert.bare':
            return ('Nomm.n2', '(Nomm.n0 1)', ('Nomm.n1', noun(t[1])), 'none')
        raise ValueError(h)

    # ---- nouns that the store does not take apart ----
    def cells(self, i, cap):
        """the number of cells of the noun, counted up to cap + 1"""
        if is_atom(i):
            return 0
        n = 1
        for kid in NODES[i]:
            n += self.cells(kid, cap - n)
            if n > cap:
                return n
        return n

    def nexpr(self, i, out, memo):
        if is_atom(i):
            return '(A %d)' % NODES[i]
        e = memo.get(i)
        if e is not None:
            return e
        nm = self.pillname.get(i)
        # a small literal (a tag with its `~`, a short tuple) is written out, so that a second fact
        # computes with it; a name of proofs/generated/Pill is opaque to `simp`
        if nm and self.cells(i, 6) > 6:
            e = 'Pill.' + nm[0]
        else:
            h, t = NODES[i]
            self.cnt['ext cells written out'] += 1
            e = '(C %s %s)' % (self.nexpr(h, out, memo), self.nexpr(t, out, memo))
            if len(e) > 300:
                nm = 'x%d' % self.cnt['x']
                self.cnt['x'] += 1
                out.append('noncomputable def %s : Noun := link_no_info%% %s' % (nm, e[1:-1]))
                e = nm
        memo[i] = e
        return e


def registry_formulas():
    """the Lean names (`Pill.by.got.battery`) of the formulas of the library arms that have a STANDING LINK: the
    second column of proofs/generated/tools/linkgen/registry-lib.txt and of proofs/generated/tools/linkgen/registry-pil.txt (the files secondfact.py reads
    its library links from, same format: ARM | BATTERY | simp or rw | TEXT)"""
    out = set()
    for reg in (os.path.join(T.FORM, 'proofs', 'generated', 'tools', 'linkgen', 'registry-lib.txt'),
                os.path.join(os.path.dirname(os.path.abspath(__file__)), 'registry-pil.txt')):
        if not os.path.exists(reg): continue
        for line in open(reg, encoding='utf8'):
            if line.startswith('#') or '|' not in line: continue
            out.add(line.split('|')[1].strip())
    return out


def build_tr(items):
    if not items:
        return 'Tr.nil'
    v = items.get(0)
    l = {n // 2: x for n, x in items.items() if n % 2 == 1}
    r = {n // 2 - 1: x for n, x in items.items() if n and n % 2 == 0}
    return ('Tr.node', 'none' if v is None else ('some', v), build_tr(l), build_tr(r))


LINKS_ONE = 40      # a table with more roots than this has its FirstFact.lean in parallel files (see "LINKS IN PARALLEL FILES")
LINKS_PER = 8       # roots per file there

# The first sentence of the header of each file of a table: what the file holds or proves.
WHAT = {
    'Store': 'The noun store of this table: the nouns that its rows name, as numbered definitions (`sN`, `xN`), so that the\n'
             'checker compares numbers and not nouns; `store_ok` and `store_below` say that the store is well formed.\n',
    'Table': 'The rows of this table, one per bell: what the bell knows of its subject (`kN`), its formula, its certificate\n'
           '(`cN`) and its claim; `table` is the table of all rows.\n',
    'TableN': 'Rows of this table, one per bell: what the bell knows of its subject (`kN`), its formula, its certificate\n'
            '(`cN`) and its claim.  The rows are spread over `Table0.lean`, `Table1.lean`, .., which lake builds at the same time.\n',
    'Tree': 'The table `table` of all rows of `Table0.lean`, `Table1.lean`, .., as a tree in which every node is a definition (`tnN`).\n',
    'RowsN': 'The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the\n'
             'certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).\n',
    'Rows': 'The checks of the listed rows of this table: the kernel runs the checker on each (`rowN_checked`).\n',
    'CheckedN': 'The checks of this table as a whole, collected node by node of its tree from the checks of the rows in\n'
           '`Rows0.lean`, `Rows1.lean`, ..: `table_socks_normal` (every row has a normal sock over the store) and `table_claims_checked` (every row with a\n'
           'claim passes the checker).\n',
    'Checked': 'The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the\n'
          'store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.\n',
    'FirstFact': 'The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm\'s formula in the pill returns what the\n'
             'Lean evaluator of nomm returns on the arm\'s nomm.  It follows from the row\'s check by the theorem of the checker.\n',
    'Defs': 'What the files `P0.lean`, `P1.lean`, .. of this directory share: the pieces `nN` of the nomms and the formulas\n'
            '`formulaN` that the first facts of this table name.\n',
    'P': 'The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm\'s formula in the pill returns what the\n'
         'Lean evaluator of nomm returns on the arm\'s nomm.  It follows from the row\'s check by the theorem of the checker.\n',
}

HEAD = """/-
%s
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.%s

open Nock

"""
FOOT = """
end Gen.%s
end Link
end Formalization
"""


def write_wide(sdir, mod, name, note, out, marks, rows, checked, fuel, nt, nr, alone=False):
    """a whole-dump table in shards: `Table0..` (the rows, independent files over the store),
    `Tree` (every node of the table's tree a definition; `table`), `Rows0..` (per row: the walk passes, by the
    kernel), `Checked` (the table closed node by node from the rows' theorems: `table_socks_normal`, `table_checked`, `table_claims_checked`).
    `alone`: an `--alone` table in shards.  Only the rows of `checked` are walked (`rowN_checked`); every
    row has `rowN_sock_normal` and `rowN_claim_checked` (a row without a certificate has the claim `any`), and `Checked` closes `table_socks_normal`
    and `table_claims_checked`, which is what `link_run` of the alone form takes; there is no `table_checked`."""
    for fn in os.listdir(sdir):
        if fn.endswith('.lean') and fn[:-5].rstrip('0123456789') in ('Table', 'Rows', 'Tree', 'Checked'):
            os.remove(os.path.join(sdir, fn))
    sec = 'noncomputable section\n\n'
    # the rows, by size
    total = sum(len(x) for x in out); per = total / nt
    shards = [[]]; acc = 0; lo = 0
    for hi in marks:
        if acc > per and len(shards) < nt:
            shards.append([]); acc = 0
        shards[-1] += out[lo:hi]; acc += sum(len(x) for x in out[lo:hi]); lo = hi
    for i, sh in enumerate(shards):
        with open(os.path.join(sdir, 'Table%d.lean' % i), 'w') as f:
            f.write('import %s.Store\n\n' % mod + HEAD % (WHAT['TableN'] + note, name) + sec + '\n'.join(sh) + '\n\nend\n' + FOOT % name)
    # the tree
    defs = []; oks = []; us = []
    def node(items):
        if not items:
            return None
        v = items.get(0)
        l = node({n // 2: x for n, x in items.items() if n % 2 == 1})
        r = node({n // 2 - 1: x for n, x in items.items() if n and n % 2 == 0})
        nm = 'tn%d' % len(defs)
        defs.append('noncomputable def %s : Tr Row := Tr.node %s %s %s' % (nm, 'none' if v is None else '(some %s)' % v, l or 'Tr.nil', r or 'Tr.nil'))
        for th, suf, pred in ((oks, 'claim_checked' if alone else 'checked', '%s (store.vars base) table fuel base' % ('rowCl' if alone else 'rowOK')), (us, 'sock_normal', 'rowU base')):
            kid = lambda x: '%s_%s' % (x, suf) if x else 'Tr.all_nil'
            th.append('theorem %s_%s : %s.all (%s) = true := %s %s %s' % (nm, suf, nm, pred,
                      'Tr.all_node_none' if v is None else 'Tr.all_node %s_%s' % (v, suf), kid(l), kid(r)))
        return nm
    root = node(rows)
    with open(os.path.join(sdir, 'Tree.lean'), 'w') as f:
        f.write(''.join('import %s.Table%d\n' % (mod, i) for i in range(len(shards))) + '\n' + HEAD % (WHAT['Tree'] + note, name))
        f.write('/-- The fuel of the total evaluation. -/\nabbrev fuel : Nat := %d\n\n' % fuel)
        f.write(sec + '\n'.join(defs) + '\n\nnoncomputable def table : Tr Row := %s\n\nend\n' % root)
        f.write(FOOT % name)
    # the rows' theorems
    walked = set(checked)
    if alone: checked = sorted(rows)
    k = (len(checked) + nr - 1) // nr
    nrs = 0
    for i in range(nr):
        part = checked[i * k:(i + 1) * k]
        if not part:
            break
        nrs += 1
        with open(os.path.join(sdir, 'Rows%d.lean' % i), 'w') as f:
            f.write('import %s.Tree\n\n' % mod + HEAD % (WHAT['RowsN'] + note, name))
            for j in part:
                if alone and j not in walked:
                    f.write('theorem row%d_claim_checked : rowCl (store.vars base) table fuel base row%d = true := by kernel_rfl\n' % (j, j))
                    f.write('theorem row%d_sock_normal : rowU base row%d = true := by kernel_rfl\n\n' % (j, j))
                    continue
                f.write('theorem row%d_checked : rowOK (store.vars base) table fuel base row%d = true := by kernel_rfl\n' % (j, j))
                if alone:
                    f.write('theorem row%d_claim_checked : rowCl (store.vars base) table fuel base row%d = true := by simp only [rowCl, row%d_checked, Bool.or_true]\n' % (j, j, j))
                f.write('theorem row%d_sock_normal : rowU base row%d = true := by kernel_rfl\n\n' % (j, j))
            f.write(FOOT % name)
    with open(os.path.join(sdir, 'Checked.lean'), 'w') as f:
        f.write(''.join('import %s.Rows%d\n' % (mod, i) for i in range(nrs)) + '\n' + HEAD % (WHAT['CheckedN'] + note, name))
        f.write('/-! The table closed node by node of its tree, from the theorems of the rows. -/\n\n')
        f.write('\n'.join(us) + '\n\n' + '\n'.join(oks) + '\n\n')
        f.write('theorem table_socks_normal : table.all (rowU base) = true := %s_sock_normal\n\n' % root)
        if alone:
            f.write('/-- Every row with a claim passes the walk (a row without one is not walked). -/\n')
            f.write('theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := %s_claim_checked\n\n' % root)
            f.write(FOOT % name)
            print('alone in shards: table shards', len(shards), 'row shards', nrs, 'tree nodes', len(defs))
            return
        f.write('/-- **The table passes the test**: every row of the dump passes the walk. -/\n')
        f.write('theorem table_checked : tabOK (store.vars base) table fuel base = true := %s_checked\n\n' % root)
        f.write('theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := tabCl_of_tabOK table_checked\n\n')
        f.write(FOOT % name)
    print('wide: table shards', len(shards), 'row shards', nrs, 'tree nodes', len(defs))


def main():
    args = sys.argv[1:]
    pill = None; outdir = os.path.join(T.FORM, 'proofs', 'generated', 'Link'); fuel = 4000
    debug = '--debug' in args
    if debug: args.remove('--debug')
    # the claims of the checked rows (check.py's mode prov with the Lean rule set, run here on the
    # table's own bells: a row that is not checked has the claim `any`); --no-claims: every claim `any`
    claims = '--no-claims' not in args
    if not claims: args.remove('--no-claims')
    grow = '--no-grow' not in args      # --no-grow: an `--alone` table is not grown by the callees of a failing bell
    if not grow: args.remove('--no-grow')
    if '--pill' in args:
        i = args.index('--pill'); pill = args[i + 1]; del args[i:i + 2]
    if '--out' in args:
        i = args.index('--out'); outdir = args[i + 1]; del args[i:i + 2]
    if '--fuel' in args:
        i = args.index('--fuel'); fuel = int(args[i + 1]); del args[i:i + 2]
    nt, nr = 24, 10
    sharded = '--shards' in args
    if '--shards' in args:
        i = args.index('--shards'); nt, nr = int(args[i + 1]), int(args[i + 2]); del args[i:i + 3]
    # --links ARM..: THE FIRST FACT ALSO FOR CHECKED ROWS THAT ARE NO ROOTS.
    # An `--alone` table grown by the callees of a failing bell holds them as checked rows (their certificates and
    # `rowJ_checked` are theorems of the table), but FirstFact.lean has `.run` for the roots only, so a second fact of such a
    # callee cannot be stated on this table.  The bells of ARM.. that are checked rows and no roots get their
    # the first fact too, under the arm's name; several bells of one name are `NAME#k` in the order of the dump, as for
    # the roots.  Nothing but FirstFact.lean reads the key.
    links = []
    if '--links' in args:
        i = args.index('--links'); j = i + 1
        while j < len(args) and not args[j].startswith('--'): j += 1
        links = [a[:-1] if a.endswith('+') else a for a in args[i + 1:j]]; del args[i:j]
    dump, pick, name, how = args[:4]
    if how != '--alone': sys.exit('firstfact.py: the mode is --alone, not ' + how)
    arms = args[4:]
    d = L.load(dump, pill)
    ck = pickle.load(open(pick, 'rb'))
    assert ck['mode'] == 'none', 'the Lean check is mode none'
    certs = ck['certs']; bad = ck['bad']; less = ck['less']; used = ck['used']; claim = {}
    rev, _ = T.lean_names(os.path.join(T.FORM, 'proofs', 'generated', 'Pill'))
    g = Gen(d, ck, rev)
    roots = []
    plus = []       # `ARM+` = the arm with the bells of no arm name that it calls (the gate of a mold)
    # A BELL OF THE LIBRARY WITH A STANDING LINK IS NO INNER BELL OF AN ARM.  An arm of a door of the
    # library (`+got:by`) has no arm name in the dump, so `ARM+` took it, and through it `+get:by` and its loop, as
    # checked rows with a first fact `rowJ`; the script of the second fact then ran the callee's Nock (the treap loop on
    # the noun of the map) where the registry has the link (`gotByT_link`).  `+` stops at such a bell: it stays a
    # row without a certificate, as the callee of an arm without `+` is, and it gets no first fact of its own even
    # where an `--alone` table is grown by it for its claim.  The test is the one secondfact.py makes: the FIRST name of the
    # formula in proofs/generated/Pill (what `nexpr` writes for `formulaJ`) is a formula of the registry.
    # Such a bell keeps the PLACE among the rows that it had as a checked row (`place`: an entry of the SPEC may
    # name the formula of a library bell by its row, `formula4` = `+has:ju` in table RegT).
    regs = registry_formulas()
    place = []
    def standing(b):
        nm = rev.get(tail(b))
        return bool(nm) and 'Pill.' + nm[0] in regs
    for a in arms:
        w = a.endswith('+')
        if w: a = a[:-1]
        bs = [b for b in d.code if a in d.names.get(tail(b), ())]
        if not bs and a.endswith('/^gate/$'):
            # `CALLER/^gate/$`: THE GATE THAT AN ARM MAKES AND HANDS TO AN ARM OF THE LIBRARY, WHERE
            # THE ARM TABLE GIVES IT NO NAME (the gate of the `+spin` of `+rewrite-args`, the gate of the second
            # `rep:by` of `+to-straight`: the bunt of the sample is computed, and the walk of the arm table does not
            # find the core).  Such a bell is called by the loop of the library arm, not by CALLER, so `CALLER+` does
            # not reach it.  It is found by its formula: the ONE bell with no arm name whose formula stands inside the
            # formula of a bell of CALLER, that a bell of CALLER reaches by calls (through the library's loop) and
            # that no bell of CALLER calls directly.  It gets the name asked for, in this table only: the first fact, its
            # row and its entry go by that name.  A table that names no such root is written as before.
            ca = a[:-len('/^gate/$')]
            cb = [x for x in d.code if ca in d.names.get(tail(x), ())]
            inside = set(); todo = [tail(x) for x in cb]
            while todo and len(inside) < 4000000:
                i = todo.pop()
                if i in inside or is_atom(i): continue
                inside.add(i); todo.extend(NODES[i])
            direct = set(c for x in cb for c in d.calls.get(x, ()))
            reach = set(); todo = list(direct)
            while todo and len(reach) < 4000000:
                x = todo.pop()
                if x in reach: continue
                reach.add(x); todo.extend(d.calls.get(x, ()))
            bs = [x for x in d.code if tail(x) in inside and x in reach and x not in direct and x not in cb and L.bell_name(d, x) is None]
            if len(bs) != 1:
                sys.exit('%s: %d bells with no arm name have their formula inside the formula of %s (one expected)' % (a, len(bs), ca))
            d.names[tail(bs[0])] = [a]
        if not bs:
            sys.exit('no bell of ' + a)
        roots += [b for b in bs if b not in roots]      # an arm named twice is one row
        if w: plus += bs
    checked = list(roots)
    place = list(roots)
    seen = set(roots); todo = list(plus)
    while todo:
        x = todo.pop()
        for c in d.calls.get(x, ()):
            if c not in seen and c in d.code and L.bell_name(d, c) is None:
                seen.add(c); place.append(c)
                if not standing(c):
                    checked.append(c); todo.append(c)
    # A `--links` ARM IS A CHECKED ROW OF THE TABLE, WHETHER OR NOT A FAILING BELL CALLS IT.  The growth below
    # takes a callee in only where a bell fails for want of its claim, and that moves with the pill: on the pill
    # of the forms five arms of the list of `RunTrap` (`+laze-past-if`, the inner trap of `+have`, ..) were rows
    # with no certificate, so they had no first fact and the second fact of the table stopped at "no row of".  The
    # bells of the list are put among the checked rows here; one that fails for want of a callee's claim is
    # grown as any other.
    for a in links:
        checked += [b for b in d.code if a in d.names.get(tail(b), ()) and b not in checked]
    if claims:
        import check as CK
        CK.LEAN[0] = True
        ck = CK.run(d, 'prov', only=set(checked))
        # A BELL OF AN `--alone` TABLE THAT FAILS FOR WANT OF A CALLEE'S CLAIM.  A row that is
        # not checked has the claim `any`; an arm of the door that calls two arms in a row then fails at the second
        # ("subject does not fit the callee": the first call's product is the new `gen`, of which the second
        # callee's bell knows the shape).  The bells that the failing bells call are then CHECKED ROWS too (with
        # their certificates, so their claims are theorems of the table), and so on while a bell fails and has a
        # callee outside; they are no roots (no first-fact theorem of their own is written for a named one).
        nadd = 0
        while grow:
            cs = set(checked); add = []
            for b in checked:
                if b in ck['bad']:
                    add += [c for c in d.calls.get(b, ()) if c in d.code and c not in cs and c not in add]
            if not add and any(b in ck['bad'] for b in checked):
                # every callee of the failing bells is in: a claim among them is too weak (its own callees have
                # the claim `any`): the next level, the callees of the rows added
                for b in checked:
                    add += [c for c in d.calls.get(b, ()) if c in d.code and c not in cs and c not in add]
            if not add: break
            checked += add; nadd += len(add)
            ck = CK.run(d, 'prov', only=set(checked))
        if nadd:
            print('grown: %d callee bells are checked rows (their claims are needed): %s' % (
                nadd, ' '.join(sorted(set(str(L.bell_name(d, b)) for b in checked[-nadd:])))))
        certs = ck['certs']; bad = ck['bad']; less = ck['less']; used = ck['used']; claim = ck['claim']
    for b in checked:
        if b in bad:
            sys.exit('fails the check: %s %s' % (L.bell_name(d, b), bad[b]))
    # SEVERAL BELLS OF ONE ARM NAME AMONG THE ROOTS.  An arm name may have more than
    # one bell in the dump (`s15/set/$/^0/$`, the gate of `(set item)` on `~`, has five: one per item mold), and
    # all of them are roots of the table that names the arm; the Lean names of the first fact (`«NAME».row`, `.at`,
    # `.nomm`, `.run`) would be written once per bell.  The k-th bell of such a name (k from 1, in the order of the
    # dump, which is the order of the roots) is `NAME#k`, in the Lean names, in the row's comment of Table.lean and
    # in `the formula of row J: NAME#k` of FirstFact.lean (where secondfact.py reads the row of an arm).  A name with ONE
    # bell among the roots is written as before: no committed table changes (a table with two could not compile).
    label = {}
    nbell = {}
    for b in roots:
        nm = L.bell_name(d, b)
        if nm: nbell[nm] = nbell.get(nm, 0) + 1
    kth = {}
    for b in roots:
        nm = L.bell_name(d, b)
        if nm and nbell[nm] > 1:
            kth[nm] = kth.get(nm, 0) + 1
            label[b] = '%s#%d' % (nm, kth[nm])
    def lname(b):
        return label.get(b) or L.bell_name(d, b)
    # --links: the bells, and their names in FirstFact.lean (`kname`; the comment of a row in Table keeps `lname`)
    linked = []; llabel = {}
    if links:
        inrow = set(checked); isroot = set(roots)
        linked = list(dict.fromkeys(b for a in links for b in d.code if b in inrow and b not in isroot and a in d.names.get(tail(b), ())))
        for a in links:
            bs = [b for b in d.code if a in d.names.get(tail(b), ())]
            miss = [b for b in bs if b not in inrow]
            if miss or not bs: print('--links: arm %s: %d bells, %d of them are no checked row of this table' % (a, len(bs), len(miss)))
        nb2 = {}; k2 = {}
        for b in roots + linked:
            nm = L.bell_name(d, b)
            if nm: nb2[nm] = nb2.get(nm, 0) + 1
        for b in roots + linked:
            nm = L.bell_name(d, b)
            if nm and nb2[nm] > 1:
                k2[nm] = k2.get(nm, 0) + 1
                llabel[b] = '%s#%d' % (nm, k2[nm])
        print('--links: the first fact for %d checked rows that are no roots' % len(linked))
    def kname(b):
        return llabel.get(b) or lname(b)
    for b in place + checked:
        g.row(b)
    cert_terms = {}
    for b in checked:
        if ck.get('unreached', {}).get(b):
            sys.exit('a node that no subject reaches: ' + str(L.bell_name(d, b)))
        cert_terms[b] = g.conv(certs[b], tail(b))
    nchecked = len(checked)
    # rows met in the certificates (the callees of the --alone bells)
    kterms = {}
    sock_diff = 0
    for b in g.rows:
        if b not in d.code:
            sys.exit('a callee with no nomm in the dump')
        kterms[b] = g.kterm(less[b])
        g.need.add(tail(b))
        cp, dt = g.ksock(less[b])
        if L.cell(cp, dt) != head(b):
            sock_diff += 1
    claim_terms = {b: g.kterm(claim[b]) for b in checked if b in claim}
    # the store: the cells that the check takes apart, and the nouns below them
    apart = set()
    for b in checked:
        u, fu = used[b]
        apart |= u; apart |= fu
    todo = list(g.need)
    while todo:
        i = todo.pop()
        if i in apart:
            for kid in NODES[i]:
                if not is_atom(kid) and kid not in g.need:
                    g.need.add(kid); todo.append(kid)
    order = sorted(g.need)
    g.newid = {i: n for n, i in enumerate(order)}
    ext_defs = []; memo = {}
    ents = {}
    ncell = 0
    for i in order:
        if i in apart:
            h, t = NODES[i]
            ents[g.newid[i]] = ('Ent.cell', g.ref(h), g.ref(t))
            ncell += 1
        else:
            ents[g.newid[i]] = ('Ent.ext', g.nexpr(i, ext_defs, memo))
    sdir = os.path.join(outdir, name)
    os.makedirs(sdir, exist_ok=True)
    mod = 'proofs.generated.Link.%s' % name
    note = 'Arms: %s (firstfact.py --%s).' % (' '.join(arms), how[2:])
    # Store.lean
    out = []
    tr = g.named(build_tr(ents), 'Tr Ent', out, 's')
    with open(os.path.join(sdir, 'Store.lean'), 'w') as f:
        f.write('import proofs.Link.Checker.Readable\nimport proofs.generated.Pill.Arms\n\n' + HEAD % (WHAT['Store'] + note, name))
        f.write('/-! The nouns that the check does not take apart. -/\n\n')
        f.write('\n'.join(ext_defs) + '\n\n/-! The store. -/\n\n' + '\n'.join(out) + '\n\n')
        f.write('noncomputable def store : Store := mkStore %s\n\ntheorem store_ok : store.OK := mkStore_ok _\n' % tr)
        # claims with provenance: the ids from `base` on are the variables of a subject's parts
        f.write('\n/-- The first id that is no noun of the store: the part of a subject at axis `a` is `base + a`. -/\n')
        f.write('abbrev base : Nat := %d\n\ntheorem store_below : store.Below base := mkStore_below _ _\n' % (max(ents) + 1 if ents else 0))
        f.write(FOOT % name)
    nstore = len(ext_defs) + len(out)
    # Table.lean
    out = []
    rows = {}
    marks = []                      # the definitions of each row end here (a shard breaks only there)
    anycl = set()                   # the rows whose claim is `K.any`
    for j, b in enumerate(g.rows):
        if b in cert_terms:
            cn = g.named(cert_terms[b], 'Cert', out, 'c')
        else:
            cn = '(Cert.n0 0)'
        kn = g.emit(kterms[b], 'K', out, 'k')
        nm = lname(b)
        cl = g.emit(claim_terms[b], 'K', out, 'k') if b in claim_terms else 'K.any'
        if cl == 'K.any': anycl.add(j)
        out.append('/-- row %d: %s -/\nnoncomputable def row%d : Row := Row.mk %s %d %s %s' % (j, nm or 'a bell with no arm name', j, kn, g.newid[tail(b)], cn, cl))
        rows[j] = 'row%d' % j
        marks.append(len(out))
    ashard = sharded      # a table in shards
    # A ROW IS WALKED ONCE, AND ONLY WHERE SOMETHING USES THE WALK.  `rowJ_checked` is used by the first fact of row J
    # (`link_run` below: the roots, the `--links` rows and the checked rows with no arm name).  `table_claims_checked` walks every
    # row whose claim is not `any`.  So in an `--alone` table: a row with a claim gets `rowJ_checked` from `table_claims_checked` (one
    # file) or `table_claims_checked` from `rowJ_checked` (shards), and a checked row with the claim `any` that has no first fact is
    # not walked at all (it stays in the table as data: a caller's certificate looks its sock up).
    extra = [b for b in checked if b not in roots and L.bell_name(d, b) is None and not standing(b)]
    has_fact = set(g.index[b] for b in roots + linked + extra)
    if ashard:
        walk = [g.index[b] for b in checked if g.index[b] in has_fact or g.index[b] not in anycl]
        write_wide(sdir, mod, name, note, out, marks, rows, walk, fuel, nt, nr, alone=ashard)
    else:
        tab = g.named(build_tr(rows), 'Tr Row', out, 't')
        with open(os.path.join(sdir, 'Table.lean'), 'w') as f:
            f.write('import %s.Store\n\n' % mod + HEAD % (WHAT['Table'] + note, name))
            f.write('\n'.join(out) + '\n\nnoncomputable def table : Tr Row := %s\n' % tab)
            f.write(FOOT % name)
    ntab = len(out)
    # Checked.lean
    if not ashard:
      with open(os.path.join(sdir, 'Checked.lean'), 'w') as f:
        f.write('import %s.Table\n\n' % mod + HEAD % (WHAT['Checked'] + note, name))
        f.write('/-- The fuel of the total evaluation. -/\nabbrev fuel : Nat := %d\n\n' % fuel)
        f.write('theorem table_socks_normal : table.all (rowU base) = true := by kernel_rfl\n\n')
        f.write('/-- Every row with a claim passes the walk (a row without one is not walked here). -/\n')
        f.write('theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := by kernel_rfl\n\n')
        for b in checked:
            j = g.index[b]
            if j not in has_fact: continue
            f.write('theorem row%d_checked : rowOK (store.vars base) table fuel base row%d = true := %s\n\n' % (j, j,
                    'by kernel_rfl' if j in anycl else 'rowOK_of_tabCl (j := %d) table_claims_checked (by kernel_rfl) (by kernel_rfl)' % j))
        f.write(FOOT % name)
    # a file to find the row that fails, with the compiled check (not part of the library)
    if debug:
        with open(os.path.join(sdir, 'debug.lean.txt'), 'w') as f:
            f.write('import %s.Table\nopen Formalization Link Gen.%s\n' % (mod, name))
            f.write('#eval (List.range %d).filter fun j => match table.get j with | some row => !(rowOK (store.vars base) table %d base row) | none => true\n' % (nchecked, fuel))
        # the compiled check needs compiled data: with --debug the data files have plain `def` (a table written with
        # --debug is for this file only: secondfact.py does not read it, and it is not what the tree holds)
        for fn in os.listdir(sdir):
            if fn.endswith('.lean') and fn[:-5].rstrip('0123456789') in ('Store', 'Table', 'Tree'):
                text = open(os.path.join(sdir, fn), encoding='utf8').read()
                open(os.path.join(sdir, fn), 'w', encoding='utf8').write(text.replace('\nnoncomputable def ', '\ndef '))
    # FirstFact.lean: the first fact of the roots
    lout = []; ldefs = []
    # a bell with no arm name (the body of a `~+`, a trap) has its first fact too, as `rowJ`: the nomm
    # of a caller reaches it by a direct call, and a second fact runs through it
    # (a library bell with a standing link has none, see `standing`)
    lcuts = []      # where the text of each root starts in `lout`
    for b in roots + linked + extra:
        lcuts.append(len(lout))
        j = g.index[b]
        nm = kname(b) or 'row%d/' % j
        q = '«%s»' % nm
        bells = set()
        nt = g.nomm_term(cert_terms[b], ldefs, memo, bells)
        nn = g.emit(nt, 'Nomm', ldefs, 'n', 'noncomputable def')
        lout.append('/-- The row of `%s`. -/\nnoncomputable abbrev %s.row : Row := row%d\n' % (nm, q, j))
        lout.append('theorem %s.row_at : table.get %d = some %s.row := by kernel_rfl\n' % (q, j, q))
        lout.append('/-- The nomm of `%s`, as the dump has it. -/\nnoncomputable def %s.nomm : Nomm := %s\n' % (nm, q, nn))
        lout.append('theorem %s.nomm_eq : nommOf store table %s.row.c = %s.nomm := by kernel_rfl\n' % (q, q, q))
        prf = 'link_run lib store_ok store_below table_socks_normal table_claims_checked %s.row_at row%d_checked gul t hx' % (q, j)
        lout.append('/-- **The first fact of `%s`**, as an equation: a direct call is `+mink` on the callee\'s Nock. -/' % nm)
        lout.append('theorem %s.runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store %s.row.k x) :\n    minkR lib gul t x (store.env %s.row.f) = nommG lib gul t x %s.nomm :=\n  %s.nomm_eq ▸ %s\n' % (q, q, q, q, q, prf))
        # the row's own formula is named too (a second fact states its theorem on it)
        for jj in sorted(bells | {j}):
            if ('bell%d_formula' % jj) not in g.cnt:
                g.cnt['bell%d_formula' % jj] = 1
                cb = g.rows[jj]
                # the formula has a name (`formulaJ`), so that a second fact states its theorem on it and the
                # call sites of the nomm meet the same term
                lout.append('/-- the formula of row %d: %s -/\nnoncomputable def formula%d : Noun := %s\n\n@[link_gen] theorem bell%d_formula : (bellAt store table %d).fol = formula%d := by kernel_rfl\n' % (jj, kname(cb), jj, g.nexpr(tail(cb), ldefs, memo), jj, jj, jj))
    # LINKS IN PARALLEL FILES.  The kernel checks the declarations of one file one after another, and every root has
    # three theorems that the kernel checks by evaluation (`.at`, `.nomm_eq`, `bellJ_formula`).  A table with more than
    # LINKS_ONE roots is therefore written as `FirstFact/Defs.lean` (the shared pieces of the nomms and of the formulas),
    # `FirstFact/P0.lean`, `FirstFact/P1.lean`, .. (LINKS_PER roots each, every file over `Defs` only, so lake builds them at
    # the same time) and `FirstFact.lean`, which imports them all and is what every other module imports.  A small
    # table keeps the one file.  secondfact.py reads the text of all of them (`links_text`).
    chunks = [x.split()[2] for x in ldefs if x.startswith('noncomputable def n')]
    defs_txt = 'open SkaModel\n\n' + '\n'.join(ldefs) + '\n\n'
    for k in range(0, len(chunks), 20):
        defs_txt += 'attribute [link_gen] ' + ' '.join(chunks[k:k + 20]) + '\n'
    ldir = os.path.join(sdir, 'FirstFact')
    parts = []
    if len(lcuts) > LINKS_ONE:
        os.makedirs(ldir, exist_ok=True)
        with open(os.path.join(ldir, 'Defs.lean'), 'w') as f:
            f.write('import %s.Checked\nimport proofs.Link.Checker.Attr\n\n' % mod + HEAD % (WHAT['Defs'] + note, name) + defs_txt + FOOT % name)
        for i in range(0, len(lcuts), LINKS_PER):
            a = lcuts[i]; b = lcuts[i + LINKS_PER] if i + LINKS_PER < len(lcuts) else len(lout)
            parts.append('P%d' % len(parts))
            with open(os.path.join(ldir, parts[-1] + '.lean'), 'w') as f:
                f.write('import %s.FirstFact.Defs\n\n' % mod + HEAD % (WHAT['P'] + note, name) + 'open SkaModel\n\n' + '\n'.join(lout[a:b]) + FOOT % name)
        with open(os.path.join(sdir, 'FirstFact.lean'), 'w') as f:
            f.write(''.join('import %s.FirstFact.%s\n' % (mod, x) for x in parts))
            f.write('\n/-\nThe first facts of the arms of the table `%s`: this file imports them all.  The pieces they share are in\n'
                    '`FirstFact/Defs.lean`, the first facts in `FirstFact/P0.lean` .. `FirstFact/P%d.lean` (those of %d bells each).\n'
                    'Written by the link script proofs/generated/tools/linkgen/firstfact.py; do not edit.\n-/\n' % (name, len(parts) - 1, LINKS_PER))
    else:
        with open(os.path.join(sdir, 'FirstFact.lean'), 'w') as f:
            f.write('import %s.Checked\nimport proofs.Link.Checker.Attr\n\n' % mod + HEAD % (WHAT['FirstFact'] + note, name))
            f.write(defs_txt)
            f.write('\n' + '\n'.join(lout))
            f.write(FOOT % name)
    # a file of an earlier run that this run did not write is removed
    if os.path.isdir(ldir):
        for fn in sorted(os.listdir(ldir)):
            if fn.endswith('.lean') and fn[:-5] not in parts + (['Defs'] if parts else []): os.remove(os.path.join(ldir, fn))
        if not os.listdir(ldir): os.rmdir(ldir)
    print('rows', len(g.rows), 'with a certificate', nchecked, 'roots', [(g.index[b], lname(b)) for b in roots])
    print('socks that are not the sock of their K (not normal):', sock_diff)
    print('store ids', len(order), 'taken apart', ncell, 'not taken apart', len(order) - ncell,
          'of them named in proofs/generated/Pill', sum(1 for i in order if i not in apart and i in rev))
    print('definitions: store', nstore, 'table', ntab)
    print('counts', dict(g.cnt))
    for fn in sorted(os.listdir(sdir)):
        p = os.path.join(sdir, fn)
        if fn.endswith('.lean'):
            print('  %s: %d lines, %d bytes' % (fn, sum(1 for _ in open(p)), os.path.getsize(p)))


if __name__ == '__main__':
    # `main` runs in a thread (its stack size is set above); a `sys.exit` there ends only the thread, silently and
    # with exit code 0 (a failed first fact looked like a success with no file): the exit is carried out here
    _exit = []
    def _run():
        try:
            main()
        except SystemExit as e:
            _exit.append(e.code)
        except BaseException:
            import traceback; traceback.print_exc(); _exit.append(1)
    t = threading.Thread(target=_run)
    t.start(); t.join()
    if _exit and _exit[0] not in (None, 0):
        if isinstance(_exit[0], str): print(_exit[0], file=sys.stderr); sys.exit(1)
        sys.exit(_exit[0])
