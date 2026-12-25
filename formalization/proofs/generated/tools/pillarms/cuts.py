#!/usr/bin/env python3
"""proofs/generated/Pill/Cuts.lean: the nouns cut out of arms, DECLARED in cuts.tsv,
not typed by hand.

    cuts.py [--pill P] [--tsv cuts.tsv] [--out ../../proofs/generated/Pill/Cuts.lean]
            [--check FILE...]

cuts.tsv, one cut per line (table-separated, `#` comments):

    name  namespace  path  how

`path` is an arm of proofs/generated/tools/pillarms/armtab.json (a Hoon path, `s6/hinted`,
`s6/comp/$/run/$`); its formula is found in the pill by pilltab.locate.
`how` finds the sub-noun by what it is, so that it survives a reorder:

    arm                  the arm's formula itself
    axis N               the sub-noun at axis N of the formula
    core K               the battery of the K-th core that the formula builds
                         (pilltab.nock_cores: [[1 B] 0 1], [8 [1 B] X], in
                         the order the Nock runs them; K from 0)
    tags T1,T2,.. [K]    the K-th (default 0) maximal `?=` chain over exactly
                         these atoms (cords without %): [6 [5 [1 t] [0 a]]
                         [1 0] REST] down to [5 [1 t] [0 a]], in any order,
                         in pre-order of the formula

Each cut is written out in full (C and A) down to the cuts named before it
in the file, and gets `theorem NAME_at : slot? AX armtab.«path».arm = some
NAME := by kernel_rfl` (AX computed here; armlean.py adds the paths to
Arms.lean).  `--check FILE...`: before the hand definitions are dropped,
compare each cut with the `def NAME : Noun :=` of these Lean files (parsed
by proofs/generated/tools/gen/nouns.py rules) and print equal / DIFFERENT.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pilltab as T                                   # noqa: E402
from pilltab import NODES, head, tail                 # noqa: E402

FORM = T.FORM


def load_tsv(path):
    rows = []
    for ln in open(path):
        ln = ln.rstrip('\n')
        if not ln.strip() or ln.startswith('#'):
            continue
        f = ln.split('\t')
        assert len(f) == 4, ln
        rows.append(dict(name=f[0], ns=f[1], path=f[2], how=f[3].split()))
    return rows


def cord(s):
    return int.from_bytes(s.encode(), 'little')


def chain(i):
    """the tags that the `?=` test at i tests, or None: a test is [5 [1 t] [0 a]]
    or [6 TEST [1 0] TEST] (a union of tags, whose forks may hold other
    unions: hint-dynamic holds hint-dynamic-stop), all on one axis a"""
    yes = T.cell(T.atom(1), T.atom(0))

    def go(i, a):
        n = NODES[i]
        if type(n) is int or type(NODES[n[0]]) is not int:
            return None
        op = NODES[n[0]]
        if op == 5:
            t = test(n[1], a)
            return None if t is None else ([t[0]], t[1])
        if op != 6 or type(NODES[n[1]]) is int:
            return None
        b, rest = NODES[n[1]]
        if type(NODES[rest]) is int or NODES[rest][0] != yes:
            return None
        x = go(b, a)
        if x is None:
            return None
        z = go(NODES[rest][1], x[1])
        return None if z is None else (x[0] + z[0], z[1])
    r = go(i, None)
    return None if r is None else r[0]


def test(arg, a):
    """[[1 t] [0 a]] -> (t, id of a), with a as given once known"""
    if type(NODES[arg]) is int:
        return None
    q, w = NODES[arg]
    if type(NODES[q]) is int or type(NODES[w]) is int:
        return None
    if NODES[NODES[q][0]] != 1 or NODES[NODES[w][0]] != 0:
        return None
    if a is not None and NODES[w][1] != a:
        return None
    t = NODES[NODES[q][1]]
    return (t, NODES[w][1]) if type(t) is int else None


def find(arm, how):
    """the sub-noun of `arm` that `how` names, and its axis"""
    kind = how[0]
    if kind == 'arm':
        return arm, 1
    if kind == 'axis':
        ax = int(how[1])
        return T.slot_or_none(ax, arm), ax
    if kind == 'core':
        k = int(how[1])
        bats = [b for b, _ in T.nock_cores(arm)]
        b = bats[k]
        return b, axis_of(arm, b)
    if kind == 'tags':
        want = sorted(cord(t) for t in how[1].split(','))
        k = int(how[2]) if len(how) > 2 else 0
        found = []
        todo = [(arm, 1)]
        while todo:
            i, ax = todo.pop()
            if type(NODES[i]) is int:
                continue
            c = chain(i)
            if c is not None and len(c) > 1:
                if sorted(c) == want:
                    found.append((i, ax))
                continue
            todo += [(tail(i), 2 * ax + 1), (head(i), 2 * ax)]
        assert len(found) > k, ('tags', how, len(found))
        return found[k]
    raise SystemExit('bad how: %s' % how)


def axis_of(hay, needle):
    todo = [(hay, 1)]
    while todo:
        i, ax = todo.pop()
        if i == needle:
            return ax
        if type(NODES[i]) is tuple:
            todo += [(tail(i), 2 * ax + 1), (head(i), 2 * ax)]
    raise KeyError('not inside')


def lit(i, names, top=True):
    out = []

    def go(i, top):
        if not top and i in names:
            out.append(names[i])
            return
        n = NODES[i]
        if type(n) is int:
            out.append('(A %s)' % (hex(n) if n > 9999 else n))
            return
        out.append('(C ' if not top else 'C ')
        go(n[0], False)
        out.append(' ')
        go(n[1], False)
        if not top:
            out.append(')')
    go(i, top)
    return ''.join(out)


def as_tuple(i):
    n = NODES[i]
    return ('A', n) if type(n) is int else ('C', as_tuple(n[0]), as_tuple(n[1]))


def main():
    a = sys.argv[1:]

    def opt(k, d):
        return a[a.index(k) + 1] if k in a else d
    pill = opt('--pill', os.path.join(FORM, 'pill', 'steel.pill'))
    rows = load_tsv(opt('--tsv', os.path.join(HERE, 'cuts.tsv')))
    out = opt('--out', os.path.join(FORM, 'proofs', 'generated', 'Pill', 'Cuts.lean'))
    tab = T.load_table(os.path.join(HERE, 'armtab.json'))
    P = T.load_pill(pill)
    bat, arm, cnoun, bad = T.locate(tab, P['core'])
    names, cuts = {}, []
    for r in rows:
        assert r['path'] in arm, ('arm not located', r['path'])
        i, ax = find(arm[r['path']], r['how'])
        assert i is not None and T.slot_or_none(ax, arm[r['path']]) == i, r
        cuts.append((r, i, ax, lit(i, names)))
        names.setdefault(i, r['name'])
    if '--check' in a:
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            'gen_nouns', os.path.join(FORM, 'proofs', 'generated', 'tools', 'gen', 'nouns.py'))
        G = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(G)
        for f in a[a.index('--check') + 1:]:
            for ln in open(f):
                m = re.match(r'^def ([A-Za-z0-9_.]+) : Noun :=\s*(.*)$', ln)
                if m:
                    G.defs.setdefault(m.group(1), m.group(2))
            # a definition whose body is on the next lines
            txt = open(f).read()
            for m in re.finditer(r'^def ([A-Za-z0-9_.]+) : Noun :=\n((?:  .*\n)+)', txt, re.M):
                G.defs[m.group(1)] = m.group(2).strip()
        for r, i, ax, _ in cuts:
            if r['name'] not in G.defs:
                print('check %s: no hand definition' % r['name'])
                continue
            print('check %s: %s' % (r['name'], 'equal' if G.eqn(('R', r['name']), as_tuple(i)) else 'DIFFERENT'))
        return
    # the bodies of the arm files are private: read them as Arms.lean does (`import all`)
    imps = [ln.rstrip('\n') for ln in open(os.path.join(FORM, 'proofs', 'generated', 'Pill', 'Arms.lean'))
            if ln.startswith('import all ')]
    L = ['module', '', 'public import proofs.generated.Pill.Arms'] + imps + ['', '/-',
         'The nouns that the link files cut out of arms.  Written by the script proofs/generated/tools/pillarms/cuts.py from\nproofs/generated/tools/pillarms/cuts.tsv and the pill;',
         'do not edit.  sha256 of the pill: %s' % P['sha'], '-/', '',
         '/-! The nouns that the link files cut out of arms, declared in',
         '`proofs/generated/tools/pillarms/cuts.tsv` by the Hoon path of the arm and what the cut is (an',
         'axis, the k-th core the arm builds, the k-th `?=` chain over a set of tags), so',
         'that a pill switch re-cuts them.  `NAME_at` puts each in its arm. -/', '',
         'set_option maxRecDepth 100000', '', '@[expose] public section', '',
         'namespace Formalization', '', 'open Nock', '']
    for r, i, ax, text in cuts:
        ns = r['ns'].split('.')
        assert ns[0] == 'Formalization', r
        L += ['namespace %s' % n for n in ns[1:]]
        L += ['', '/-- `%s` of `%s` (`proofs/generated/tools/pillarms/cuts.tsv`). -/' % (' '.join(r['how']), r['path']),
              'def %s : Noun :=' % r['name'], '  ' + text, '',
              'theorem %s_at : slot? %d Pill.armtab.«%s».arm = some %s := by kernel_rfl'
              % (r['name'], ax, r['path'], r['name']), '']
        L += ['end %s' % n for n in reversed(ns[1:])] + ['']
    L += ['end Formalization', '']
    open(out, 'w').write('\n'.join(L))
    print('%s: %d cuts' % (out, len(cuts)))
    for r, i, ax, _ in cuts:
        print('  %s = %s at %d of %s' % (r['name'], ' '.join(r['how']), ax, r['path']))


if __name__ == '__main__':
    main()
