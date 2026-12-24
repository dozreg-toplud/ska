#!/usr/bin/env python3
# usage (from formalization/; it reads a generated file: run it through K/tools/heavy.sh as every script here)
#   python3 -I tools/linkgen/l2parts.py TABLE chain N     Gen/TABLE/L2.lean as a CHAIN of modules TABLE.L2p0, L2p1, ..
#   python3 -I tools/linkgen/l2parts.py TABLE cases [--accept ARM..]   the entries of L2.lean that are in no part, EACH ITS OWN TABLE
"""l2parts.py (track PIL, run twelve, from helper k33's `splitl2.py` and `casepart.py`): LAYER TWO OF A TABLE IN PARTS.

Why.  lake builds a module in one process and prints its lines when the module ends.  The layer two of the scratch
table of the trap of `+run` holds 84 to 155 callee entries before the first case of the trap: one process over 13 GB,
twenty minutes before a line of the case is seen, and every case of every track builds the callees again.

  chain N   the entries of L2.lean, N to a module, `L2p0` (the file's head and imports) .. `L2pK`, each importing the
            one before; the text of every entry is the generated text; the `#print axioms` line of a theorem stands
            in the part that states it (k33's `splitl2.py`, byte for byte: a chain it wrote stays up to date).  For
            the CALLEE entries: built once, never again while their text stands.
  cases     for a later L2.lean of the same table (the same callee entries first, then the entries of the cases):
            every entry that stands in a part must have the part's text, and the lines before the first entry must
            be the part's (else `MOVED`, exit 1: the chain is of another kit or another list; nothing is written);
            every other entry becomes the one entry of a table of its own, `Gen/TABLEc_TAG/L2.lean` (TAG = what
            follows `@` in the arm, or the whole arm where that is not unique; the namespace stays `Gen.TABLE`),
            over the LAST part, with an import of another such table only where its text names a declaration of
            that table (`..@Bn0` names `..@Rn0`; the trap names every case).  So a case that fails blocks no other
            case, the real build of a case is one small module (`build.sh LOG lemmas.Link.Gen.TABLEc_TAG.L2`), and
            its debug run is `where.sh LOG TABLEc_TAG '@TAG».l2k' ROUNDS` over the BUILT callees.
            Imports of the whole file that the chain's head does not have go to the case tables, except
            `..Mold.Once..` (k33: they hold names that a chain built without them made itself).
            `--accept ARM..`: these entries of the parts may differ from L2.lean (a part whose text was patched
            by hand before it was built: say which, the line `ACCEPTED` names them; the STATEMENT of such an
            entry must still be the generated one, which this script does not check).

A file is written only when its text changes (lake's trace is the hash of the text).  The last line printed names the
lake targets.  `cases` reads the parts as they stand in the tree, so the parts must be the BUILT ones (copied with
the built tree, never regenerated apart).
"""
import os
import re
import sys

LIMIT = 40_000_000
MARK = '/-- What the bell of `'


def chain(table, n):
    """k33's splitl2.py, unchanged but for the names and the limit"""
    d = os.path.join('lemmas', 'Link', 'Gen', table)
    src = open(os.path.join(d, 'L2.lean'), encoding='utf8').read(LIMIT)
    lines = src.split('\n')
    ns = lines.index('namespace Formalization')
    head = [i for i, x in enumerate(lines) if x.startswith('import ')]
    end = lines.index('end Gen.' + table)
    opts = [x for x in lines[:ns] if x.startswith('set_option ')]
    j = ns
    while not lines[j].startswith('/-- The set type'): j += 1
    nsp = lines[ns:j]                                   # namespaces and `open`
    cuts = [i for i in range(j, end) if lines[i].startswith(MARK)]
    tail = lines[end:]
    prints = [x for k in (lines[j:end], tail) for x in k if x.startswith('#print axioms')]
    pre = lines[j:cuts[0]]
    ents = [lines[a:b] for a, b in zip(cuts, cuts[1:] + [end])]
    groups = [ents[i:i + n] for i in range(0, len(ents), n)]
    mod = 'lemmas.Link.Gen.%s' % table
    used = 0
    keep = set()
    for k, g in enumerate(groups):
        body = [x for e in g for x in e if not x.startswith('#print axioms')]
        if k == 0: body = pre + body
        txt = '\n'.join(body)
        pr = [p for p in prints if ('theorem ' + p.split()[-1].replace('Formalization.Link.Gen.%s.' % table, '')) in txt]
        used += len(pr)
        imp = [lines[i] for i in head] if k == 0 else ['import %s.L2p%d' % (mod, k - 1)]
        s = '\n'.join(imp + [''] + opts + [''] + nsp + [txt, ''] + pr + ['', 'end Gen.' + table, 'end Link', 'end Formalization']) + '\n'
        keep.add('L2p%d.lean' % k)
        print('L2p%d: %d entries, first %s, prints %d, %s' % (k, len(g), g[0][0][len(MARK):].split('`')[0], len(pr), put(os.path.join(d, 'L2p%d.lean' % k), s)))
    for fn in sorted(os.listdir(d)):
        if re.fullmatch(r'L2p\d+\.lean', fn) and fn not in keep:
            os.remove(os.path.join(d, fn)); print('removed', fn)
    print('entries', len(ents), 'parts', len(groups), 'print lines', len(prints), 'placed', used)
    print('TARGET %s.L2p%d' % (mod, len(groups) - 1))


def put(path, text):
    old = open(path, encoding='utf8').read(LIMIT) if os.path.exists(path) else None
    if old == text:
        return 'same'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, 'w', encoding='utf8').write(text)
    return 'written' if old is None else 'CHANGED'


def parse(path, table):
    """the imports, options, namespaces, the lines before the first entry, the entries (arm, lines), the print lines"""
    lines = open(path, encoding='utf8').read(LIMIT).split('\n')
    if len(lines) > 400000:
        sys.exit('l2parts.py: %s has over 400000 lines' % path)
    ns = lines.index('namespace Formalization')
    j = ns
    while j < len(lines) and (lines[j].startswith('namespace ') or lines[j].startswith('open ') or not lines[j].strip()):
        j += 1
    end = lines.index('end Gen.' + table)
    cuts = [i for i in range(j, end) if lines[i].startswith(MARK)]
    if not cuts:
        sys.exit('l2parts.py: no entry in ' + path)
    ents = []
    for a, b in zip(cuts, cuts[1:] + [end]):
        e = lines[a:b]
        # an entry ends before the closing block of its file (`#print axioms ..`, `l2_axioms`)
        q = next((k for k, z in enumerate(e) if z.startswith('#print axioms') or z.startswith('/-- Every layer two of this file')), len(e))
        e = e[:q]
        while e and not e[-1].strip():
            e.pop()
        ents.append((lines[a][len(MARK):].split('`')[0], e))
    return dict(imports=[x for x in lines[:ns] if x.startswith('import ')],
                opts=[x for x in lines[:ns] if x.startswith('set_option ')], nsp=lines[ns:j],
                pre=[x for x in lines[j:cuts[0]] if x.strip()], ents=ents,
                prints=[x for x in lines[j:] if x.startswith('#print axioms') and not x.endswith(' l2_axioms')])


def defined(body):
    """the names a text declares"""
    out = []
    for x in body:
        m = re.match(r'(?:noncomputable def|theorem|def|abbrev|instance|lemma)\s+(«[^»]*»[\w.]*|[\w.]+)', x)
        if m:
            out.append(m.group(1))
    return out


def cases(table, accept):
    d = os.path.join('lemmas', 'Link', 'Gen', table)
    f = parse(os.path.join(d, 'L2.lean'), table)
    parts = sorted((int(m.group(1)), fn) for fn in os.listdir(d) for m in [re.fullmatch(r'L2p(\d+)\.lean', fn)] if m)
    if not parts:
        sys.exit('l2parts.py: no part L2p*.lean in %s: the chain of the callee entries comes first' % d)
    inpart = {}
    for k, fn in parts:
        g = parse(os.path.join(d, fn), table)
        if k == 0:
            pre0, imp0 = g['pre'], set(g['imports'])
        for arm, body in g['ents']:
            inpart[arm] = (k, body)
    moved = []
    if f['pre'] != pre0:
        moved.append('the lines before the first entry (%d against %d of L2p0)' % (len(f['pre']), len(pre0)))
    carried = []
    stars = []
    same = 0
    for arm, body in f['ents']:
        if arm in inpart:
            old = inpart[arm][1]
            if carried or stars:
                moved.append('%s (an entry of a part stands behind an entry of no part)' % arm)
            if body == old:
                same += 1
            elif body[:len(old)] == old:
                same += 1
                carried = body[len(old):]      # what the NEXT entry wrote before its own first line
            elif arm in accept:
                print('ACCEPTED: %s differs from its part L2p%d' % (arm, inpart[arm][0]))
            else:
                moved.append('%s (part L2p%d)' % (arm, inpart[arm][0]))
        else:
            stars.append((arm, carried + body))
            carried = []
    if moved:
        print('MOVED, nothing written: %d texts are not the text of the parts: %s' % (len(moved), '; '.join(moved[:6])))
        sys.exit(1)
    tags = [re.sub(r'[^A-Za-z0-9]+', '_', a.split('@')[-1]).strip('_') if '@' in a else None for a, _ in stars]
    names = []
    for (arm, _), t in zip(stars, tags):
        if t is None or tags.count(t) > 1:
            t = re.sub(r'[^A-Za-z0-9]+', '_', arm).strip('_')
        names.append('%sc_%s' % (table, t))
    if len(set(names)) != len(names):
        sys.exit('l2parts.py: two entries of one name: %s' % sorted(n for n in names if names.count(n) > 1)[:4])
    more = [x for x in dict.fromkeys(f['imports']) if x not in imp0 and '.Mold.Once' not in x]
    last = 'import lemmas.Link.Gen.%s.L2p%d' % (table, parts[-1][0])
    decl = [defined(body) for _, body in stars]
    targets = []
    for i, (arm, body) in enumerate(stars):
        text = '\n'.join(body)
        deps = [names[k] for k in range(i) if any(re.search(re.escape(nm) + r'(?![A-Za-z0-9_])', text) for nm in decl[k])]
        imp = [last] + more + ['import lemmas.Link.Gen.%s.L2' % x for x in deps]
        mine = set(decl[i])
        pr = [p for p in f['prints'] if p[len('#print axioms '):].strip().replace('Formalization.Link.Gen.%s.' % table, '') in mine]
        s = '\n'.join(imp + [''] + f['opts'] + [''] + f['nsp'] + [text, ''] + pr + ['', 'end Gen.' + table, 'end Link', 'end Formalization']) + '\n'
        how = put(os.path.join('lemmas', 'Link', 'Gen', names[i], 'L2.lean'), s)
        targets.append('lemmas.Link.Gen.%s.L2' % names[i])
        print('%s: %s; %d lines; over %s; print lines %d; %s' % (names[i], arm, len(body), ' '.join(deps) or 'the parts only', len(pr), how))
    print('entries %d: %d have the text of their part, %d are tables of their own; imports beside the last part: %d' % (len(f['ents']), same, len(stars), len(more)))
    print('TARGETS ' + ' '.join(targets))


if len(sys.argv) == 4 and sys.argv[2] == 'chain':
    chain(sys.argv[1], int(sys.argv[3]))
elif len(sys.argv) == 3 and sys.argv[2] == 'cases':
    cases(sys.argv[1], [])
elif len(sys.argv) > 4 and sys.argv[2] == 'cases' and sys.argv[3] == '--accept':
    cases(sys.argv[1], sys.argv[4:])
else:
    sys.exit('usage: l2parts.py TABLE chain N | l2parts.py TABLE cases [--accept ARM..]')
