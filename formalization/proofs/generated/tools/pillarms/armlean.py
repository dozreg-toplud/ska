#!/usr/bin/env python3
"""proofs/generated/Pill/Arms.lean: the arms of the pill by Hoon path.

    armlean.py [--paths cited.json] [--out ../../proofs/generated/Pill/Arms.lean]

For every arm path P of the list (default: proofs/generated/tools/pillarms/cited.json, the arms
that files outside proofs/generated/Pill cite by axis, from axischeck.py; with the arms
that proofs/generated/tools/gen/*.py locate by path and that Lean files outside proofs/generated/Pill
name as `armtab.«P».arm/bax/cax`, and those of cuts.tsv) and its core
Q, in the namespace `Formalization.Pill.armtab`:

    def «Q».bat : Noun          the battery of Q: its proofs/generated/Pill name, or
                                (slot? AX N).getD (A 0) for the nearest named
                                noun N that holds it at axis AX
    def «P».arm : Noun          the same for the arm's formula
    abbrev «P».bax / «P».cax    the arm's axis in the battery / in the core
    theorem «P».arm_at : slot? «P».bax «Q».bat = some «P».arm
    theorem «Q».bat_at : slot? AX core = some «Q».bat     (a spine core)

all by `kernel_rfl`.  A link file that cites `armtab.«s6/hinted».arm_at`
needs no edit when a switch renames the hash names or moves the arm: the
script re-emits the file from the table and the names.
"""
import glob
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FORM = os.path.normpath(os.path.join(HERE, '..', '..', '..', '..'))


def main():
    a = sys.argv[1:]

    def opt(k, d):
        return a[a.index(k) + 1] if k in a else d
    tab = json.load(open(HERE + '/armtab.json'))
    nam = json.load(open(HERE + '/names.json'))
    paths = json.load(open(opt('--paths', HERE + '/cited.json')))
    # the arms that the scripts locate by path (proofs/generated/tools/gen/*.py: `arm('P')`, `lax('P', ..)`,
    # ...) and that files outside proofs/generated/Pill name as `armtab.«P».arm/bax/cax`
    seen = set(paths)
    pre = re.compile(r"\b(?:arm|arm_of|_arm_of|armat|bax|cax|lax)\(\s*'([^']+)'")
    lre = re.compile(r'armtab\.«([^»]+)»\.(?:arm|bax|cax|arm_at)\b')
    # a battery that a file names directly (`armtab.«s6/comp/$».bat`) with no arm of that core cited
    bre = re.compile(r'armtab\.«([^»]+)»\.bat\b')
    extra = []
    named_cores = set()
    for f in sorted(glob.glob(FORM + '/proofs/generated/tools/gen/*.py')):
        extra += pre.findall(open(f).read())
    for ln in open(FORM + '/proofs/generated/tools/gen/MANIFEST.tsv'):
        if not ln.startswith('#'):
            extra += [w.split('@')[0] for w in ln.split('\t')[1].split() if re.match(r's\d+/', w)]
    for f in sorted(glob.glob(FORM + '/proofs/**/*.lean', recursive=True)):
        if '/proofs/generated/Pill/' not in f:
            text = open(f).read()
            extra += lre.findall(text)
            named_cores |= set(bre.findall(text))
    for p in extra:
        h, _, r = p.partition('/')
        p = tab['alias'].get(h, h) + ('/' + r if r else '')
        if p not in seen and p in tab['arms']:
            seen.add(p)
            paths.append(p)
    # and the arms that cuts.tsv cuts nouns out of (proofs/generated/Pill/Cuts.lean, cuts.py)
    for ln in open(HERE + '/cuts.tsv'):
        f = ln.rstrip('\n').split('\t')
        if len(f) == 4 and not ln.startswith('#') and f[2] not in paths:
            paths.append(f[2])
    out = opt('--out', FORM + '/proofs/generated/Pill/Arms.lean')
    facts = open(FORM + '/proofs/generated/Pill/Facts.lean').read().split('\n')
    imports = [ln for ln in facts if ln.startswith('public import') or ln.startswith('import all')]
    sha = [ln for ln in facts if ln.startswith('sha256 of the pill')]

    def term(e, kind):
        names = e.get(kind, [])
        if names:
            return names[0]
        nm, ax = e['in']
        return '((slot? %d %s).getD (A 0))' % (ax, nm)
    # the cores of the cited arms, and every spine core (the files outside proofs/generated/Pill name a
    # spine battery as `armtab.«s6».bat`, never by its hash name)
    spine = [q for q, c in tab['cores'].items() if c['kind'] == 'spine']
    cores = sorted(set(p.rsplit('/', 1)[0] for p in paths) | set(spine) | set(q for q in named_cores if q in tab['cores']))
    L = ['module', '']
    L += ['public import proofs.Nock.Fuel'] + imports
    L += ['', '/-', 'The arms of the pill by their Hoon path.  Written by the script proofs/generated/tools/pillarms/armlean.py from\nproofs/generated/tools/pillarms/armtab.json and',
          'names.json; do not edit.  ' + (sha[0] if sha else ''), '-/', '',
          '/-! The arms that the link files cite by axis, by their Hoon path:',
          '`armtab.«path».arm` is the formula of the arm, `armtab.«core».bat`',
          'the battery of its core, and `armtab.«path».arm_at` puts the one in the other',
          'at the arm\'s battery axis.  Paths: `s<i>` the i-th core of the tail spine of',
          '`core` (s0 = `core`, s1 = `interp`, s2 = `cor`, s5 the optimizer, s6 the',
          'compiler core `K`, s8 = `ana`, s10 = `lib`), then arm names, `$` the arm of a',
          'gate. -/', '', 'set_option maxRecDepth 100000', '', '@[expose] public section', '',
          'namespace Formalization', 'namespace Pill', 'namespace armtab', '', 'open Nock', '']
    for q in cores:
        e = nam['cores'][q]
        L.append('def «%s».bat : Noun := %s' % (q, term(e, 'battery')))
        c = tab['cores'][q]
        if c['abs'] is not None:
            L.append('')
            L.append('theorem «%s».bat_at : slot? %d core = some «%s».bat := by kernel_rfl'
                     % (q, 2 * c['abs'], q))
        L.append('')
    for p in paths:
        q = p.rsplit('/', 1)[0]
        e = nam['arms'][p]
        t = tab['arms'][p]
        L.append('def «%s».arm : Noun := %s' % (p, term(e, 'arm')))
        L.append('')
        L.append('/-- `%s`: its axis in the battery of its core. -/' % p)
        L.append('abbrev «%s».bax : Nat := %d' % (p, t['bax']))
        L.append('')
        L.append('/-- `%s`: its axis in its core (the `[9 cax ..]` of a caller)%s. -/' % (
            p, '' if t['abs'] is None else '; axis %d of `core`' % t['abs']))
        L.append('abbrev «%s».cax : Nat := %d' % (p, t['cax']))
        L.append('')
        L.append('theorem «%s».arm_at : slot? «%s».bax «%s».bat = some «%s».arm := by kernel_rfl'
                 % (p, p, q, p))
        L.append('')
    L += ['end armtab', 'end Pill', 'end Formalization', '']
    open(out, 'w').write('\n'.join(L))
    print('%s: %d cores, %d arms' % (out, len(cores), len(paths)))


if __name__ == '__main__':
    main()
