#!/usr/bin/env python3
"""aliasfold.py (track X9, 2026-12-05, TEST ONLY): the 20 raw straights where `ReadsIn` fails
(track O3's finding 2; track O4's finding 3: `+alias` crashes on an undefined jump argument on an
edge it walks).  Is every block that passes an undefined register as a jump argument reachable
ONLY through the side of a `%brz` / `%brn` on a register that an earlier test on every path to it
already decided the other way (O4's witness `fold`), so that `+alias`'s fold removes the edge?

  aliasfold.py tools/hoon/rawinvdump.txt        (output tools/hoon/aliasfold.txt)

The straights are O3's (`rawinvdump.py --dump`: index, kind, n-args, ok, pes, soft, softreq,
the blocks in Polish notation).  The program, per straight (the CFG is acyclic: `StInv.rank`):
  * DEF: the arguments `0 .. n-args - 1`, the parameters and the products of the ops;
  * a BAD edge: a jump that passes a register outside DEF; a bad block: one with a bad edge;
  * the FOLDED graph: blocks in topological order from block 0; the facts at a block are the
    facts every feasible incoming edge carries (meet: equal on all); a `%brz s` / `%brn s` whose
    `s` has a fact takes one side only (`%brz`: 0 the first jump, otherwise the second; `%brn`:
    0 the first, 1 or nonzero the second); the first side of an UNDECIDED `%brz` / `%brn` gives
    `s` the fact 0, the second gives 1 (`%brn`) or nonzero (`%brz`), a decided one keeps the fact
    (track X10: `+alias` folds it into a hop); a parameter gets the fact its
    arguments all carry, an argument `~` agreeing with every fact (`+param-info` joins only the
    arguments that are there).  No other fact (the values of `%imm` are mugs in the dump);
  * a bad edge is BEHIND A FOLDED TEST when it is not feasible in the folded graph.
And the candidate premise's Bool twin on all straights: `ReadsIn` at the blocks the folded walk
reaches (the reads of the ops, the end's own registers, and the arguments of FEASIBLE jumps are
in DEF), next to `ReadsIn` (O3's clause 12: every reachable block, all its reads).
"""
import sys

ARITY = {'imm': 2, 'mov': 2, 'inc': 2, 'con': 3, 'hed': 2, 'tal': 2, 'cel': 1, 'lob': 1, 'equ': 2,
         'hsp': 2, 'hse': 2, 'hdp': 3, 'hde': 3, 'hmp': 3, 'hme': 3, 'hcp': 2, 'hce': 2,
         'spy': 3, 'nok': 3, 'cal': 3, 'caf': 4, 'cam': 4, 'csl': 3, 'csf': 4, 'csm': 4}
# per op: the indices of the fields that are registers read, a list of registers read, the product
READS = {'imm': [], 'mov': [0], 'inc': [0], 'con': [0, 1], 'hed': [0], 'tal': [0], 'cel': [0],
         'lob': [0], 'equ': [0, 1], 'hsp': [], 'hse': [], 'hdp': [1], 'hde': [1], 'hcp': [], 'hce': [],
         'spy': [0, 1], 'nok': [0, 1], 'csl': [1], 'csf': [1], 'csm': [1]}
LISTS = {'hmp': 1, 'hme': 1, 'cal': 1, 'caf': 1, 'cam': 1}
DST = {'imm': 1, 'mov': 1, 'inc': 1, 'con': 2, 'hed': 1, 'tal': 1, 'spy': 2, 'nok': 2,
       'cal': 2, 'caf': 2, 'cam': 2, 'csl': 2, 'csf': 2, 'csm': 2}
TARITY = {'clq': 3, 'eqq': 4, 'brn': 3, 'brz': 3, 'hop': 1, 'jmp': 2, 'jmf': 3, 'jsp': 2, 'jsf': 3,
          'don': 1, 'bom': 1}


ANY, MISSING = object(), object()


def cord(n):
    return n.to_bytes((n.bit_length() + 7) // 8, 'little').decode('latin-1')


def parse(s):
    st = []
    for t in reversed(s.split('.')):
        if t == 'c':
            h = st.pop(); tl = st.pop(); st.append((h, tl))
        else:
            st.append(int(t))
    assert len(st) == 1
    return st[0]


def lst(n):
    out = []
    while n != 0:
        out.append(n[0]); n = n[1]
    return out


def fields(n, k):
    out = []
    for _ in range(k - 1):
        out.append(n[0]); n = n[1]
    out.append(n)
    return out


def jmp(j):
    args, there = j
    return [None if a == 0 else a[1] for a in lst(args)], there


def blob(b):
    par, (body, fin) = b
    ops = []
    for p in lst(body):
        tag = cord(p[0]); f = fields(p[1], ARITY[tag])
        rd = [f[i] for i in READS.get(tag, [])] + (lst(f[LISTS[tag]]) if tag in LISTS else [])
        ops.append((tag, rd, f[DST[tag]] if tag in DST else None))
    tag = cord(fin[0]); f = fields(fin[1], TARITY[tag])
    if tag in ('clq', 'brn', 'brz'):
        own, js = [f[0]], [jmp(f[1]), jmp(f[2])]
    elif tag == 'eqq':
        own, js = [f[0], f[1]], [jmp(f[2]), jmp(f[3])]
    elif tag == 'hop':
        own, js = [], [jmp(f[0])]
    elif tag in ('jmp', 'jmf'):
        own, js = lst(f[1]), []
    elif tag in ('jsp', 'jsf', 'don'):
        own, js = [f[1] if tag != 'don' else f[0]], []
    else:
        own, js = [], []
    return dict(par=lst(par), ops=ops, tag=tag, s=f[0] if tag in ('brn', 'brz') else None, own=own, js=js)


def topo(bl):
    seen, out = set(), []
    stack = [(0, iter([t for _, t in bl[0]['js']]))]
    seen.add(0)
    while stack:
        o, it = stack[-1]
        nxt = next(it, None)
        if nxt is None:
            stack.pop(); out.append(o)
        elif nxt not in seen and nxt in bl:
            seen.add(nxt); stack.append((nxt, iter([t for _, t in bl[nxt]['js']])))
    return out[::-1]


SINGLE = False   # `--single` (track X10): refine at a test's side only when the target has ONE
                 # predecessor in the raw graph, as `+alias` does (`?^  t.pre  info`, line 8446)


def analyse(nargs, bl):
    D = set(range(nargs))
    npre = {}
    for b in bl.values():
        for _, t in b['js']:
            npre[t] = npre.get(t, 0) + 1
    for b in bl.values():
        D.update(b['par'])
        D.update(d for _, _, d in b['ops'] if d is not None)
    order = topo(bl)
    reach = set(order)
    inc = {o: [] for o in bl}          # target -> list of facts carried by feasible edges
    feas = set()                       # feasible edges (o, i)
    live = set()
    for o in order:
        b = bl[o]
        if o == 0:
            F = {}
        elif not inc[o]:
            continue
        else:
            # the meet; ANY (a parameter whose argument on that edge is `~`) agrees with every fact,
            # as `+param-info` joins only the arguments that are there
            F = {}
            for r in set().union(*inc[o]):
                vs = [f.get(r, MISSING) for f in inc[o]]
                vs = [v for v in vs if v is not ANY]
                if vs and MISSING not in vs and all(v == vs[0] for v in vs):
                    F[r] = vs[0]
        live.add(o)
        sides = list(range(len(b['js'])))
        if b['tag'] in ('brz', 'brn') and b['s'] in F:
            v = F[b['s']]
            sides = [0] if v == 0 else [1]
        for i in sides:
            args, t = b['js'][i]
            if t not in bl:
                continue
            G = dict(F)
            if b['tag'] in ('brz', 'brn') and b['s'] not in F and (not SINGLE or npre.get(t, 0) == 1):
                # track X10: only an UNDECIDED test refines; at a decided one `+alias` folds the
                # test into a hop and the register keeps its fact (X9 put `nz` there, which met
                # the kept `1` at a join and lost it: straight 591, block 1083)
                G[b['s']] = 0 if i == 0 else (1 if b['tag'] == 'brn' else 'nz')
            # the parameters of the target get the facts of their arguments
            for p, a in zip(bl[t]['par'], args):
                if a is None:
                    G[p] = ANY
                elif a in G:
                    G[p] = G[a]
            inc[t].append(G)
            feas.add((o, i))
    bad = {}
    for o, b in bl.items():
        for i, (args, t) in enumerate(b['js']):
            u = [a for a in args if a is not None and a not in D]
            if u:
                bad.setdefault(o, []).append((i, t, u))
    reads = lambda b: [r for _, rd, _ in b['ops'] for r in rd] + b['own']
    readsin = all(all(r in D for r in reads(bl[o]) + [a for args, _ in bl[o]['js'] for a in args if a is not None])
                  for o in reach)
    twin = all(all(r in D for r in reads(bl[o])) and
               all(a in D for i, (args, _) in enumerate(bl[o]['js']) if (o, i) in feas for a in args if a is not None)
               for o in live)
    return D, bad, reach, live, feas, readsin, twin


def main(path):
    rows = []
    n_ri = n_tw = 0
    tot = 0
    for line in open(path):
        w = line.split()
        if not w:
            continue
        i, kind, nargs = int(w[0]), int(w[1]), int(w[2])
        bl = {o: blob(b) for o, b in (x for x in lst(parse(w[7])))}
        D, bad, reach, live, feas, readsin, twin = analyse(nargs, bl)
        tot += 1
        n_ri += readsin; n_tw += twin
        if bad:
            rows.append((i, kind, nargs, len(bl), bad, reach, live, feas, readsin, twin))
    print('# aliasfold.py %s: the straights with a jump argument outside DEF (see the docstring)' % path)
    print('# index n-args blocks | bad blocks: label(side>target: registers) reachable live behind-a-folded-test')
    yes = no = 0
    for i, kind, nargs, nb, bad, reach, live, feas, readsin, twin in rows:
        parts = []
        for o, es in sorted(bad.items()):
            for side, t, u in es:
                f = (o, side) not in feas
                yes += f; no += not f
                parts.append('%d(%d>%d: %s) %s %s %s' % (o, side, t, ','.join(map(str, u)), o in reach, o in live,
                                                         'yes' if f else 'NO'))
        print('%4d %d %4d | %s | ReadsIn %s, twin %s' % (i, nargs, nb, '; '.join(parts), readsin, twin))
    print('# straights: %d; with a bad edge: %d; bad edges behind a folded test: %d, not: %d' % (tot, len(rows), yes, no))
    print('# ReadsIn holds on %d of %d; the twin (ReadsIn at the folded walk) holds on %d of %d' % (n_ri, tot, n_tw, tot))


if __name__ == '__main__':
    if '--single' in sys.argv:
        SINGLE = True
        sys.argv.remove('--single')
    main(sys.argv[1])
