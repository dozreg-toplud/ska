#!/usr/bin/env python3
# usage: python3 proofs/generated/tools/linkgen/closure.py DUMP.jam CHECK.pickle [ARM ...]   (which bells are in a closed checked table)
# Run it under a memory cap, for example `proofs/generated/tools/capped.sh 6G`.
"""A table that is `CodeOK` must hold every callee of its bells, so a bell that fails the check takes its
transitive callers out.  Prints the size of the largest closed checked set, and for each ARM (an armtab
path) whether its bells are in it and the size of the callee closure of each."""
import sys, pickle, collections
import skalib as L
d = L.load(sys.argv[1])
ck = pickle.load(open(sys.argv[2], 'rb'))
bad = set(ck['bad'])
callers = collections.defaultdict(set)
for b, cs in d.calls.items():
    for c in cs:
        callers[c].add(b)
out = set(bad); todo = list(bad)
while todo:
    b = todo.pop()
    for c in callers[b]:
        if c not in out:
            out.add(c); todo.append(c)
good = set(d.code) - out
print('mode', ck['mode'], 'bells', len(d.code), 'failed', len(bad), 'failed or calling a failed one', len(out), 'closed checked set', len(good))
def closure(b):
    seen = {b}; todo = [b]
    while todo:
        x = todo.pop()
        for c in d.calls.get(x, ()):
            if c not in seen:
                seen.add(c); todo.append(c)
    return seen
for arm in sys.argv[3:]:
    for b in d.code:
        if arm in d.names.get(L.tail(b), ()):
            cl = closure(b)
            print('  ', arm, 'in closed set' if b in good else 'OUT', 'callee closure', len(cl), 'of them failed', len(cl & bad),
                  [L.bell_name(d, x) for x in cl & bad][:6])
