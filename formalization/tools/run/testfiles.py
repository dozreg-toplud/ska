#!/usr/bin/env python3
# usage: python3 tools/run/testfiles.py CLOSURE.tsv NAME=FILE.lean ...   (from formalization/, after tools/run/testcopy.sh: writes checks/RunT/Test/NAME.lean, the check file FILE.lean with its imports replaced by every copy under checks/RunT and every file of lemmas/Run/Model, so that its #guards run on the models of this tree)
import sys, os, re

def mods(root, skip=None):
    out = []
    for d, _, fs in os.walk(root):
        if skip and d.startswith(skip):
            continue
        for f in fs:
            if f.endswith('.lean'):
                out.append(os.path.join(d, f)[:-5].replace('/', '.'))
    return sorted(out)

imports = mods('checks/RunT', 'checks/RunT/Test') + mods('lemmas/Run/Model')
os.makedirs('checks/RunT/Test', exist_ok=True)
names = {s.split('\t')[0] for s in open(sys.argv[1], encoding='utf-8')}
own_ns = set()
def opens(ln):
    # `open NS (a b ..)`: only the names that the closure holds
    g = re.match(r'^open (\S+) \(([^)]*)\)\s*$', ln)
    if not g:
        # `open A B ..`: only the namespaces that the closure holds (a relative one is kept)
        h = re.match(r'^open((?: [A-Za-z0-9_.]+)+)\s*$', ln)
        if not h:
            return ln
        keep = [x for x in h.group(1).split() if not x.startswith('Formalization.') or x.split('.')[-1] in own_ns
                or any(n.startswith(x + '.') for n in names)]
        return 'open ' + ' '.join(keep) if keep else ''
    ns = g.group(1)
    keep = [x for x in g.group(2).split() if any(n == ns + '.' + x or n.endswith('.' + ns + '.' + x) for n in names)]
    return f"open {ns} ({' '.join(keep)})" if keep else ''
for a in sys.argv[2:]:
    name, f = a.split('=')
    allc = mods('checks/RunT', 'checks/RunT/Test')
    own = [m for m in allc if m.endswith('.' + name)]
    imports = allc + mods('lemmas/Run/Model')
    if own:
        # the copies that stand on the copy of FILE itself are left out, with that copy
        imp = {m: [g.group(1) for s in open(m.replace('.', '/') + '.lean', encoding='utf-8')
                   for g in [re.match(r'^import\s+(\S+)', s)] if g] for m in allc}
        bad = set(own)
        while True:
            more = {m for m in allc if m not in bad and any(x in bad for x in imp[m])}
            if not more:
                break
            bad |= more
        imports = [m for m in imports if m not in bad]
    text = open(f, encoding='utf-8').read().split('\n')
    own_ns = {g.group(1).split('.')[-1] for s in text for g in [re.match(r'^namespace\s+(\S+)', s)] if g}
    body = [opens(s) for s in text if not re.match(r'^import\s', s)]
    open(f'checks/RunT/Test/{name}.lean', 'w', encoding='utf-8').write(
        '\n'.join(f'import {m}' for m in imports) + '\n' + '\n'.join(body))
    print(name, sum(1 for s in body if s.startswith('#guard')), 'guards')
