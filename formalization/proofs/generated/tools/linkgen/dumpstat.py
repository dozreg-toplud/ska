#!/usr/bin/env python3
# usage: python3 proofs/generated/tools/linkgen/dumpstat.py DUMP.jam [PILL]   (statistics of a dump of skadump.sh)
# Run it under a memory cap, for example `proofs/generated/tools/capped.sh 6G`.
import sys, collections
import skalib as L
from skalib import NODES, head, tail, is_atom

d = L.load(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
print('bells', len(d.code), 'root in code', d.root in d.code)
tags = collections.Counter(); direct = indirect = means = 0
ind_sites = collections.defaultdict(int); nodes = 0
unk = set()
for b, (nm, pure, total) in d.code.items():
    seen = [nm]
    while seen:
        n = seen.pop(); nodes += 1
        tag, kids, ex = L.nomm_kids(n)
        tags[tag] += 1
        if tag == 2:
            if ex is None:
                indirect += 1; ind_sites[b] += 1
            else:
                direct += 1
                if ex[0] not in d.code: unk.add(ex[0])
        if tag == 'mean':
            means += 1
            if ex[0] not in d.code: unk.add(ex[0])
        seen.extend(kids)
print('nomm nodes', nodes, 'direct', direct, 'indirect', indirect, 'mean', means, 'callee bells not in code', len(unk))
print('tags', dict(tags))
# bells per arm
byarm = collections.defaultdict(list); noname = []
fols = collections.defaultdict(list)
for b in d.code:
    fols[tail(b)].append(b)
    nmn = L.bell_name(d, b)
    (byarm[nmn].append(b) if nmn else noname.append(b))
print('distinct formulas', len(fols), 'named formulas (arm of armtab)', len(byarm), 'bells with no arm name', len(noname),
      'distinct formulas among them', len({tail(b) for b in noname}))
hist = collections.Counter(len(v) for v in fols.values())
print('bells per formula histogram', sorted(hist.items()))
print('formulas with several bells:')
for f, bs in sorted(fols.items(), key=lambda kv: -len(kv[1])):
    if len(bs) > 1:
        print('  ', len(bs), d.names.get(f, ['?'])[:3])
print('bells with indirect calls:', len(ind_sites))
for b, c in sorted(ind_sites.items(), key=lambda kv: -kv[1]):
    print('  ', c, L.bell_name(d, b), 'fol size', N_size(tail(b)) if False else '')
