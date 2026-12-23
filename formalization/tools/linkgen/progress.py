#!/usr/bin/env python3
# usage: python3 tools/linkgen/progress.py DUMP.jam CHECK.pickle BUILD.log [--tsv OUT.tsv]   (through heavy.sh 6G)
"""progress.py (track PIL): THE TABLE of the generated links, one row per arm that the poke reaches.

  arm        the named arm (the bells of its `$` and of its inner traps are counted with it)
  bells      bells of the dump under that name / of them with a certificate of layer one (check.py)
  L1         the arm is a root of a table of tables.txt (layer one is a Lean theorem, `«ARM».run`)
  L2         `«ARM».l2` is in the build log with the three standard axioms; its time (`L2TIME`, ms)
  hand       what l2gen.py's SPEC says of the arm (keys), and whether it takes `hl1` / `hl2`
  next       for an arm without layer two: the first step that stops it, found from the dump alone:
               L1        a bell of it has no certificate
               gate      its nomm calls a formula that is computed (a gate passed as a value, a wet gate)
               lib       it calls an arm of the library that has no standing link in l2gen.py (named)
               callees   an arm of nock-compilation.hoon that it calls has no layer two yet (count)
               ready     nothing of the above: the header, the molds and the model's name are what is left
The totals are printed; the rows go to OUT.tsv.  Nothing here is trusted by a proof.
"""
import sys, os, re, pickle, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import skalib as L
from skalib import NODES, tail
import l2gen

# THE LIST of what a generated link asks of its caller, i.e. what `PokeModel` has to discharge from the poke's
# entry.  It grows with the arms; add a line when a new arm asks for something new.
HCTX = [
    'WHAT THE TOP MUST SUPPLY (every hypothesis of a generated `.l2` that is not an argument of the model):',
    ' H1 `hctx : den st ARM_ctxK ctx`: the context of the gate fits what the bell of the arm knows of it.  It holds:',
    '    a. the battery of the door `+comp` and its payload (the compiler core) as literals of the store (pill nouns);',
    '    b. `mode.gen = %run` in every bell of a code-emitting arm (FINDING 1: `dropping` is folded to `|`);',
    '    c. `sofs.gen = ~` (the last field of `line-short`) in the bells of `+must`, `+must-at`, `+soft-new`, `+kerf`,',
    '       `+set-tag`, `+split-sure`, `+into-sure`, .. (their sock ends `[any any any 0]` after `cond`);',
    '    d. in the bell of `+run-shape`: a fresh `gen` (re 0, bo 1, blocks, tags, cond, soft, sofp all `~`).',
    '    A caller hands a callee its `hctx` by `den_door` (battery and payload by `K.le`, the seven fields of `gen` by',
    '    `den_gen`, the frame `[cache soft sofp sofs]` by `den_from`); at the top it comes from the poke.',
    ' H2 `hrun : g.drop = false`: the model side of H1.b, on every door arm.',
    ' H3 `hl1 : slot? 131071 ctx = some Pill.layer1` (the `Lay` arms) and `hl2 : slot? 262143 pay = some Pill.layer2`',
    '    (door arms; axis 1048575 of the door core for a pure arm of the door): the standing links of the library',
    '    are stated on `Pill.layer1/2`; passed down by callers, discharged once by `Pill.core_layer2`.',
    ' H4 `h0 : axe ≠ 0` on `+lay-slot`: a precondition outside the domain of the model (`laySlot` at axis 0).',
    ' H5 a gate passed to `+turn` returns on every item (`turn_l2` asks its link over `nock`); so far only literal gates.',
]

def norm(p):
    c = p.rstrip('+').split('/')
    while len(c) > 1 and (c[-1] == '$' or c[-1].startswith('^')): c.pop()
    return '/'.join(c)

def main():
    args = sys.argv[1:]
    tsv = None
    if '--tsv' in args:
        i = args.index('--tsv'); tsv = args[i + 1]; del args[i:i + 2]
    dump, pick, log = args
    d = L.load(dump)
    ck = pickle.load(open(pick, 'rb'))
    bad = ck['bad']
    # the tables
    roots = {}; l2 = {}
    for line in open(os.path.join(HERE, 'tables.txt')):
        if line.startswith('#') or '|' not in line: continue
        head, one, two = [x.strip() for x in line.split('|')]
        for a in one.split(): roots[norm(a)] = head.split()[0]
        for a in two.split(): l2[norm(a)] = [head.split()[0], None, False, a]
    logt = open(log, encoding='utf8', errors='replace').read()
    for a, ms in re.findall(r'L2TIME (\S+) (\d+) ms', logt):
        if norm(a) in l2: l2[norm(a)][1] = int(ms)
    for nm, ax in re.findall(r"'Formalization\.Link\.Gen\.\w+\.«([^»]+)»\.l2' depends on axioms: \[([^\]]*)\]", logt):
        if nm in l2: l2[nm][2] = (' '.join(ax.split()) == 'propext, Classical.choice, Quot.sound')      # a long name wraps the list
    okbuild = 'Build completed successfully' in logt
    # the arms
    arms = collections.OrderedDict()
    for b, (nm, pure, total) in d.code.items():
        name = L.bell_name(d, b)
        if name is None: continue
        r = arms.setdefault(norm(name), dict(bells=0, ok=0, ind=0, callees=set()))
        r['bells'] += 1; r['ok'] += b not in bad
        seen = [nm]
        while seen:
            n = seen.pop()
            tag, kids, ex = L.nomm_kids(n)
            if tag == 2:
                if ex is None: r['ind'] += 1
                else:
                    cn = L.bell_name(d, ex[0])
                    r['callees'].add(norm(cn) if cn else 'fol:%d' % tail(ex[0]))
            seen.extend(kids)
    stdnames = set(norm(x) for x in list(l2gen.STDLIB) + l2gen.STDARMS)
    lib = lambda a: re.match(r's1[0-7]/', a) is not None
    rows = []
    for a, r in arms.items():
        sp = l2gen.SPEC.get(a + '/$', l2gen.SPEC.get(a, {}))
        hl = ' '.join(sorted(set(re.findall(r'\((hl\d)', ' '.join(sp.get('hyps', []))))))
        done = a in l2 and l2[a][2] and okbuild
        nxt = ''
        if not done and not lib(a):
            miss = sorted(c for c in r['callees'] if lib(c) and c not in stdnames and c != a)
            # a library arm of a door has no name: it is known by its formula (STDLEM); not counted here
            cal = sorted(c for c in r['callees'] if not lib(c) and not c.startswith('fol:') and c != a and not (c in l2 and l2[c][2]))
            if r['ok'] < r['bells']: nxt = 'L1'
            elif r['ind']: nxt = 'gate'
            elif miss: nxt = 'lib ' + ' '.join(miss)
            elif cal: nxt = 'callees %d' % len(cal)
            else: nxt = 'ready'
        rows.append((a, 'library' if lib(a) else 'compiler', r['bells'], r['ok'], roots.get(a, ''), 'yes' if done else '',
                     l2[a][1] if a in l2 and l2[a][1] is not None else '', ' '.join(sorted(sp)), hl, nxt))
    if tsv:
        with open(tsv, 'w') as f:
            f.write('# CAVEATS (do not quote a number of this table without them):\n'
                    '# 1. `next` is only the FIRST step that stops an arm, found from the dump alone; an arm counted under\n'
                    '#    `lib` or `callees` can also need a mold, a door state, a gate as a value.\n'
                    '# 2. `ready` says only that nothing of L1 / gate / lib / callees stops it: the header, the molds and the\n'
                    "#    model's name are still to do, and the mold gates (`+$` arms, no model function) are counted in it.\n"
                    '# 3. `certified` is the Python check (check.py --mode none --lean); layer one is a Lean theorem only for\n'
                    '#    the arms with an `L1 table`.  `L2 ms` is the time of the theorem in the build of this run.\n'
                    '# 4. A library arm of a door has no name in the dump: it is known by its formula and not counted.\n')
            for line in HCTX: f.write('# ' + line + '\n')
            f.write('arm\tside\tbells\tcertified\tL1 table\tL2\tL2 ms\tSPEC keys\thl\tnext\n')
            for x in rows: f.write('\t'.join(str(y) for y in x) + '\n')
    for side in ('compiler', 'library'):
        rs = [x for x in rows if x[1] == side]
        print('%s: %d arms reached, %d bells, %d with a certificate of layer one' % (side, len(rs), sum(x[2] for x in rs), sum(x[3] for x in rs)))
        print('  layer one a Lean theorem (root of a table): %d' % sum(1 for x in rs if x[4]))
        asm = [x[0] for x in rs if x[5] and 'assume' in x[7].split()]
        print('  layer two generated and built: %d   (taking hl1/hl2: %d; TAKING THE LINK OF A CALLEE AS A HYPOTHESIS, a named premise: %d%s)' % (
            sum(1 for x in rs if x[5]), sum(1 for x in rs if x[5] and x[8]), len(asm), (' ' + ' '.join(asm)) if asm else ''))
        if side == 'compiler':
            c = collections.Counter(x[9].split()[0] for x in rs if x[9])
            print('  the rest, by the first step that stops it: ' + ', '.join('%s %d' % kv for kv in sorted(c.items(), key=lambda kv: -kv[1])))
            lm = collections.Counter(m for x in rs if x[9].startswith('lib ') for m in x[9].split()[1:])
            print('  library arms asked for, with no standing link in l2gen (callers): ' + ', '.join('%s %d' % kv for kv in lm.most_common(12)))
    print('layer two, per arm (ms): ' + ', '.join('%s %s' % (x[0], x[6]) for x in rows if x[5]))
    print('the build: ' + ('exit 0' if okbuild else 'FAILED'))

if __name__ == '__main__':
    main()
