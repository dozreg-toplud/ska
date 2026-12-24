#!/usr/bin/env python3
# usage: python3 tools/linkgen/progress.py DUMP.jam CHECK.pickle BUILD.log [--tsv OUT.tsv]   (through heavy.sh 6G)
#   --heavy HEAVY-BUILD.log (k35): also the tables of tables-heavy.txt, closed by the log of the heavy audit
#   --premises OUT.tsv (run eleven): every named hypothesis of every generated theorem `.l2` / `.l2k` of the tables of
#   tables.txt, with its class (`pill`, `slot`, `callee`, `other`; see `pclass`): the source of S/pil/PREMISES.md
"""progress.py (track PIL): THE TABLE of the generated links, one row per arm that the poke reaches.

  arm        the named arm (the bells of its `$` and of its inner traps are counted with it)
  bells      bells of the dump under that name / of them with a certificate of layer one (check.py)
  L1         the arm is a root of a table of tables.txt (layer one is a Lean theorem, `«ARM».run`)
  writes     COLUMN ONE, "the generator writes a theorem": `yes`, or the first cause why l2gen.py cannot state the
             arm: `header` (no `|=` with `^-` read for the gate), `mold M..` (a mold of the sample or the product
             is not in MOLDS), `model F` (no definition `F` in lemmas/Run/Model, lemmas/Link/ModelAux.lean,
             lemmas/Link/ModelEq), `trap B..` (an inner bell of the arm, a trap or an inner gate, has no `trap`
             entry in the SPEC table).  It says NOTHING about the script: the statement can be written.
             The causes are a reading of the entry, the Hoon and the model's text; where the arm is in the
             layer-two list of a table and `theorem «ARM».l2` STANDS in the generated file, that fact wins (the
             entry writer stated the arm another way: inner bells by a hand `pre`, a model of `imports`).
  L2         COLUMN TWO, "the script closes": `«ARM».l2` is in the build log with the three standard axioms; its
             time (`L2TIME`, ms).  Only an arm of the layer-two column of tables.txt can have it.
  hand       what l2gen.py's SPEC says of the arm (keys), and whether it takes `hl1` / `hl2`
  next       for an arm without layer two: the first step that stops it, found from the dump alone:
               L1        a bell of it has no certificate
               gate      its nomm calls a formula that is computed (a gate passed as a value, a wet gate)
               lib       it calls an arm of the library that has no standing link in l2gen.py (named)
               fold      it calls an arm of the library that takes a gate and has a row of the gate key (FOLDS of
                         l2gen.py: `+roll`, `+turn`, `+murn`, `+spin`, `+lien`, `+levy`, `+skim`, `+skip`; `+biff` by `alts`): what is
                         left is an entry with `fold=` (and the gate's `trap` entry where the gate is a bell)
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

# OFF THE TOP (track PG, on the coordinator's list of 12-23): arms that the dump reaches and the top never asks.  They
# are taken out of every open count below and shown apart, with the reason.  Add a line only with the caller chased.
OFFTOP = {
    's4/hot-diff': 'called only at Hoon 10011..10020, the `%jets` branch of the poke; `ovumOf?` is `none` on `%jets`',
    's4/hot-stale': 'the same: only the `%jets` branch calls it',
    's4/del-bells': 'the same: only the `%jets` branch calls it',
    's8/ska-cole-settle': 'the same: only the `%jets` branch calls it',
    's9/ring': 'a mold gate; its callers (PIL, in the dump): the item gate of `(list (pair ring jets-comp-info))` in the `%jets` branch of the mold `ovum` (Hoon 9860), and `hot-stale`',
    's7/jets-comp-info': 'a mold gate; its only caller is the same item gate of the `%jets` branch of the mold `ovum`',
}
# NOT in the list: `s7/map-regs`.  It has two bells in the dump (`s7/map-regs/$/$`, called by the straightener
# `to-straight/$/^3/$/^0/$` at Hoon 7154, and its gate `s7/map-regs/$/$/^1/$` under `+turn`): it is on the top.

def norm(p):
    c = p.rstrip('+').split('/')
    while len(c) > 1 and (c[-1] == '$' or c[-1].startswith('^')): c.pop()
    return '/'.join(c)

def model_defs():
    return l2gen.model_defs()

def gate_of(a, raws):
    """the bell of the arm's gate: `a/$`; of a CURRIED gate (`|=  ren  |=  b`, a wet `|*  a  |*  b`: `s7/map-regs`,
    `s8/dif-ju`, `s8/uni-ju`) the first bell is `a/$/$`; an arm that is a bell by its own name is `a`"""
    g = a
    for _ in range(3):
        g += '/$'
        if g in raws: return g
    return a if a in raws else a + '/$'


WRITTEN = {}


def written(table, a):
    """is `theorem «a».l2` in the generated file of the table (the statement IS written, whatever the causes say)?"""
    if table not in WRITTEN:
        p = os.path.join(l2gen.FORM, 'lemmas', 'Link', 'Gen', table, 'L2.lean')
        WRITTEN[table] = set(re.findall(r'^theorem «([^»]+)»\.l2[ \n]', open(p, encoding='utf8').read(), re.M)) if os.path.exists(p) else set()
    return a in WRITTEN[table]


PREM = {}
PREM_CTX = ('hctx', 'hrun', 'hx', 'hs', 'he', 'hd')


def pclass(name, text):
    """the class of a named binder `(hNAME : TEXT)` of a generated theorem.  None = no premise: a variable whose name
    starts with `h` (`hot : FinMap Noun Unit`), or the arm's own context (the mode, the bunt sample, what the bell knows
    of a part: `hk_*`, a `den st ..`, the door fact `ctx = C bat (..)`, the frame's name `fr = softFrame ..`).
    `pill` = a slot of the context is a core of the pill (`hl1`, `hl2`, `hlib`); `slot` = a noun of the context is the
    encoding of a typed value (`slot? 52 pay = some (codeTabNoun cod)`, `callsN = FinMap.toNoun ..`): the caller pays it
    where its context is the pill's; `grow` = a law of the growing form's parameters (`R` reflexive and transitive,
    `P c`): the caller picks `R` and `P`; `callee` = the link of a callee (its text holds a run); `other` = any other
    premise (`axe ≠ 0`, `h_ring`, `h_snd`, a map of the context is EMPTY)"""
    if name in PREM_CTX or name.startswith('hk_') or text.startswith('den st'): return None
    if not re.search(r'[=≠≤<→∀∃∧∨¬↔]', text) and re.match(r'(Bool|Noun|Nat|FinMap|List|Option|Nomm|Bell)\b', text): return None
    if re.match(r'(ctx|fr) = ', text): return None
    if re.match(r'slot\? \d+ \w+ = some \(?Pill\.', text): return 'pill'
    if 'minkR' in text or 'Mink ' in text: return 'callee'
    if text.startswith('slot? '): return 'slot'
    if re.match(r'\w+ = ', text): return 'other' if '.empty' in text else 'slot'
    if name in ('hR0', 'hRt', 'hP'): return 'grow'
    return 'other'


def binders(line):
    """the named hypotheses `(hNAME : TEXT)` at depth 0 of a theorem's first line"""
    out = []; depth = 0; start = None
    for i, ch in enumerate(line[:400000]):
        if ch == '(':
            if depth == 0: start = i
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0 and start is not None:
                m = re.match(r'(h\w*) : (.*)$', line[start + 1:i], re.S)
                if m: out.append((m.group(1), m.group(2)))
                start = None
            if depth < 0: break
    return out


def premises(table):
    """{theorem name with its suffix (`s6/comp/$/emit.l2`): [(class, name, text)]} of the table's generated L2.lean;
    the hypotheses of the arm's own context are left out"""
    if table not in PREM:
        PREM[table] = {}
        p = os.path.join(l2gen.FORM, 'lemmas', 'Link', 'Gen', table, 'L2.lean')
        if os.path.exists(p):
            with open(p, encoding='utf8') as f:
                for line in f:
                    m = re.match(r'theorem «([^»]+)»\.(l2k?) ', line)
                    if m: PREM[table][m.group(1) + '.' + m.group(2)] = [(pclass(n, x), n, x) for n, x in binders(line) if pclass(n, x)]
    return PREM[table]


def model_known(model, sp):
    """the model's name has a definition: in the model tree (l2gen.model_defs), or in a module of the entry's
    `imports` (`calleeNeedG` of lemmas/Link/CacheForm.lean)"""
    name = model.split('.')[-1]
    if name in model_defs(): return True
    for m in sp.get('imports', []):
        f = os.path.join(l2gen.FORM, m.replace('.', os.sep) + '.lean')
        if os.path.exists(f) and re.search(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected |partial )*(?:def|abbrev) (?:[\w.]+\.)?%s(?![\w\'])' % re.escape(name),
                                           open(f, encoding='utf8').read(), re.M): return True
    return False


def writes(a, raws, table=None):
    """'' if l2gen.py can STATE layer two of the arm `a` (every named bell of it), else the first cause"""
    if table and written(table, a): return ''
    gate = gate_of(a, raws)
    sp = l2gen.spec_of(gate, raws)
    short = a.split('/')[-1]
    molds = []
    # A MOLD GATE AT ITS BUNT (key `bunt`, PIL's table `Bunt`): the entry is the statement; no header, no model
    if 'bunt' in sp: return ''
    if 'trap' not in sp:
        try:
            args, res = l2gen.hoon_header(sp.get('hoon', a))
        except (SystemExit, ValueError, IndexError):
            return 'header'
        # (track PG, run three) `([], None)` = a mold arm `+$`, a wet gate `|*`: stated by its entry alone
        if res is None and not ('renc' in sp and any(k in sp for k in ('binders', 'sample', 'call'))): return 'header'
        if 'binders' not in sp: molds += [mo for _, mo in args]
        if 'renc' not in sp: molds.append(res[1] if isinstance(res, tuple) else res)
    else:
        molds += [mo for _, mo in sp['trap']['vars']] + [sp['trap']['res']]
    miss = sorted(set(m for m in molds if not l2gen.has_mold(m)))
    if miss: return 'mold ' + ' | '.join(miss)
    model = sp.get('model', l2gen.camel(short))
    if not model_known(model, sp): return 'model ' + model
    # THE STATEMENT MUST TYPECHECK (run six: a sweep of the arms "written and not closed" found a third of them
    # with a statement that does not): the model is called on the faces of the sample unless the entry says
    # otherwise (`call`, `binders`, `open`), so it must take as many arguments; a model in the state of the soft
    # walk (`CMS`) or of the straightener (`RM`) has no statement form yet.  Read off the model's text.
    sig = l2gen.model_sig(model)
    if sig and 'trap' not in sp:
        # (an entry that writes the product itself, `renc` / `rtype` or the final-cache form, has its statement)
        mo = re.match(r'(CMS|RM)\b', sig[1])
        # (track PG, run three) `CMS` on an arm of the door HAS a form since PIL's run nine (the door on `GenSf`, `sfy`
        # of l2gen.py: `sf` is set where the model is in `CMS` and the arm is of the door); `RM` has none
        isdoor = sp.get('door', isinstance(res, tuple) or res in ('_gen', 'gen'))
        if mo and not ('renc' in sp or 'cache' in sp) and not (mo.group(1) == 'CMS' and isdoor): return 'form ' + mo.group(1)
        if not any(k in sp for k in ('call', 'binders', 'open')) and sig[0] != len(args):
            return 'signature %s takes %d, the sample has %d' % (model, sig[0], len(args))
    # an inner bell is stated when it has a trap entry (written, or derived from the Hoon) AND its model is named
    def stated(x):
        try: spx = l2gen.spec_of(x)
        except SystemExit: return False
        return 'trap' in spx and ('call' in spx or 'model' in spx)
    inner = sorted(x for x in raws if x != gate and x != a and not stated(x))
    if inner: return 'trap ' + ' '.join(inner)
    return ''

def main():
    args = sys.argv[1:]
    tsv = None
    if '--tsv' in args:
        i = args.index('--tsv'); tsv = args[i + 1]; del args[i:i + 2]
    prem_out = None
    if '--premises' in args:
        i = args.index('--premises'); prem_out = args[i + 1]; del args[i:i + 2]
    heavy = None
    if '--heavy' in args:       # the build log of a green heavy audit (K/tools/ma-heavy.sh): counts the tables of tables-heavy.txt
        i = args.index('--heavy'); heavy = args[i + 1]; del args[i:i + 2]
    dump, pick, log = args
    d = L.load(dump)
    ck = pickle.load(open(pick, 'rb'))
    bad = ck['bad']
    # the tables
    roots = {}; l2 = {}; multi = {}
    second = {}     # `ARM/$@TAG` of a layer-two list: a SECOND STATEMENT of the row of ARM (key `row`), not an arm
    rows = open(os.path.join(HERE, 'tables.txt')).readlines()
    if heavy: rows += open(os.path.join(HERE, 'tables-heavy.txt')).readlines()
    for line in rows:
        if line.startswith('#') or '|' not in line: continue
        head, one, two = [x.strip() for x in line.split('|')]
        for a in one.split(): roots[norm(a)] = head.split()[0]
        for a in two.split():
            if '@' in a: second[re.sub(r'/\$(@\w+)$', r'\1', a)] = [head.split()[0], False, a]
            elif '#' in a:
                # (track PG, run three) ONE BELL OF SEVERAL OF A NAME (`NAME#k`, `NAME#of:CALLER`; `bell_base` of
                # l2gen.py): the arm NAME has its layer two when EVERY bell of the name NAME has its theorem
                # `«NAME#k».l2` in the log (counted below, against the number of bells of that name in the dump)
                b0 = a.split('#')[0]
                l2.setdefault(norm(b0), [head.split()[0], None, False, a])
                multi[l2gen.thm_name(b0)] = [norm(b0), b0, set()]
            else: l2[norm(a)] = [head.split()[0], None, False, a]
    logt = open(log, encoding='utf8', errors='replace').read()
    if heavy: logt += '\n' + open(heavy, encoding='utf8', errors='replace').read()
    for a, ms in re.findall(r'L2TIME (\S+) (\d+) ms', logt):
        if norm(a) in l2: l2[norm(a)][1] = int(ms)
    for nm, ax in re.findall(r"'Formalization\.Link\.Gen\.\w+\.«([^»]+)»\.l2' depends on axioms: \[([^\]]*)\]", logt):
        std = (' '.join(ax.split()) == 'propext, Classical.choice, Quot.sound')      # a long name wraps the list
        if nm in l2 and nm not in multi: l2[nm][2] = std
        mk = re.fullmatch(r'(.*)#(\d+)', nm)
        if mk and mk.group(1) in multi and std: multi[mk.group(1)][2].add(mk.group(2))
        if nm in second: second[nm][1] = std
    okbuild = 'Build completed successfully' in logt
    # the arms
    arms = collections.OrderedDict(); nraw = {}
    for b, (nm, pure, total) in d.code.items():
        name = L.bell_name(d, b)
        if name is None: continue
        r = arms.setdefault(norm(name), dict(bells=0, ok=0, ind=0, callees=set(), raws=set()))
        r['bells'] += 1; r['ok'] += b not in bad; r['raws'].add(name)
        nraw[name] = nraw.get(name, 0) + 1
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
    for tn, (a_, b0, ks) in multi.items():
        l2[a_][2] = len(ks) > 0 and len(ks) == nraw.get(b0, 0)
        multi[tn].append(nraw.get(b0, 0))
    # AN ARM OF THE HOON WITH THE FORMULA OF ANOTHER (`+laze-ent-if` and `+ent-if`): the dump has one bell and one name
    # for the two.  An entry `'OTHER/$': dict(row='ARM/$')` makes OTHER an arm of this table under its own name (its
    # statement has its own model): no bell of its own, the callees of the row's arm.
    rowarms = {}
    for e, spe in l2gen.SPEC.items():
        if 'row' in spe and '@' not in e and norm(e) not in arms and norm(spe['row']) in arms:
            ra = arms[norm(spe['row'])]
            arms[norm(e)] = dict(bells=0, ok=0, ind=ra['ind'], callees=set(ra['callees']), raws={e})
            rowarms[norm(e)] = norm(spe['row'])
    # the other names of a counted bell's formula that have NO such entry (seen, not counted)
    twins = {}
    for b in d.code:
        ps = d.names.get(tail(b)) or []
        nm0 = L.bell_name(d, b)
        if nm0 is None or re.match(r's1[0-7]/', nm0): continue
        for q in ps:
            if norm(q) != norm(nm0) and norm(q) not in arms and not re.search(r'/\^\d+(/|$)', q): twins.setdefault(norm(q), norm(nm0))
    stdnames = set(norm(x) for x in list(l2gen.STDLIB) + l2gen.STDARMS)
    lib = lambda a: re.match(r's1[0-7]/', a) is not None
    # the library arms that take a gate and have a row of the gate key (track PG)
    foldnames = set('s15/' + f['bat'].split('.')[1] for f in l2gen.FOLDS.values() if f['bat'].count('.') == 2) | {'s15/biff'}
    rows = []
    for a, r in arms.items():
        g0 = gate_of(a, r['raws'])
        sp = l2gen.spec_of(g0, r['raws']) if g0 in r['raws'] else l2gen.SPEC.get(a, {})
        # `hl1`, `hl2`, `hlib`: a slot of the context is a core of the pill itself (one kind, discharged at the pill)
        hl = ' '.join(sorted(set(re.findall(r'\((hl\w+)', ' '.join(sp.get('hyps', []))))))
        done = a in l2 and l2[a][2] and okbuild
        nxt = ''
        if not done and not lib(a):
            miss0 = sorted(c for c in r['callees'] if lib(c) and c not in stdnames and c != a)
            miss = [c for c in miss0 if c not in foldnames]; fold = [c for c in miss0 if c in foldnames]
            # a library arm of a door has no name: it is known by its formula (STDLEM); not counted here
            cal = sorted(c for c in r['callees'] if not lib(c) and not c.startswith('fol:') and c != a and not (c in l2 and l2[c][2]))
            if r['ok'] < r['bells']: nxt = 'L1'
            elif r['ind']: nxt = 'gate'
            elif miss: nxt = 'lib ' + ' '.join(miss)
            elif fold: nxt = 'fold ' + ' '.join(fold)
            elif cal: nxt = 'callees %d' % len(cal)
            else: nxt = 'ready'
        w = '' if lib(a) else (writes(a, r['raws'], l2[a][0] if a in l2 else None) or 'yes')
        rows.append((a, 'library' if lib(a) else 'compiler', r['bells'], r['ok'], roots.get(a, ''), 'yes' if done else '',
                     l2[a][1] if a in l2 and l2[a][1] is not None else '', ' '.join(sorted(k for k in sp if not k.startswith('_'))), hl, nxt,
                     w, l2[a][0] if a in l2 else '', 'off' if a in OFFTOP else ''))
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
            f.write('# 5. `writes` (column one) is about the STATEMENT only; `L2` (column two) is the built theorem.  An arm with\n'
                    '#    `writes = yes` and no `L2` is either not in a table (not tried in a build) or was tried and its\n'
                    '#    script does not close (it is then taken out of tables.txt: the build of the tree stays green).\n')
            f.write('# 6. `top` = `off`: the arm is OFF THE TOP (the list `OFFTOP` of progress.py, with the reason); it is in no\n'
                    '#    count of the printed totals after the line "arms reached".\n')
            f.write('arm\tside\tbells\tcertified\tL1 table\tL2\tL2 ms\tSPEC keys\thl\tnext\twrites\tL2 table\ttop\n')
            for x in rows: f.write('\t'.join(str(y) for y in x) + '\n')
    for side in ('compiler', 'library'):
        rs = [x for x in rows if x[1] == side]
        nrow = sum(1 for x in rs if x[0] in rowarms)
        print('%s: %d arms reached, %d bells, %d with a certificate of layer one' % (side, len(rs) - nrow, sum(x[2] for x in rs), sum(x[3] for x in rs))
              + ('; and %d arm with the formula of another, counted below under its own name by its entry `row=` (%s)'
                 % (nrow, ', '.join('%s on the row of %s' % (a, rowarms[a]) for a in sorted(rowarms))) if nrow and side == 'compiler' else ''))
        print('  layer one a Lean theorem (root of a table): %d' % sum(1 for x in rs if x[4]))
        off = [x for x in rs if x[12]]
        if off:
            print('  OFF THE TOP, in no count below (%d): ' % len(off) + '; '.join(
                '%s (%s%s)' % (x[0], OFFTOP[x[0]], ', closed' if x[5] else '') for x in off))
            rs = [x for x in rs if not x[12]]
            print('  on the top: %d arms' % len(rs) + (' (%d of the dump + %d by `row=`)' % (len(rs) - nrow, nrow) if nrow else ''))
        for a in OFFTOP:
            if side == 'compiler' and a not in arms: print('  (off the top and not in the dump: %s)' % a)
        asm = [x[0] for x in rs if x[5] and 'assume' in x[7].split()]
        # (run eleven) the three classes of a closed arm, off the header of its built theorem
        pcal = []; poth = []
        for x in rs:
            if not x[5] or not x[11]: continue
            ps = premises(x[11]).get(x[0] + '.l2', []) + premises(x[11]).get(x[0] + '.l2k', [])
            if any(c == 'callee' for c, _, _ in ps) or x[0] in asm: pcal.append(x[0])
            elif any(c == 'other' for c, _, _ in ps): poth.append('%s (%s)' % (x[0], ' '.join(sorted(set(n for c, n, _ in ps if c == 'other')))))
        if side == 'compiler':
            wr = [x for x in rs if x[10] == 'yes']
            print('  COLUMN ONE, the generator WRITES a theorem (header read, molds known, model defined, traps have templates): %d'
                  '   (of them in the layer-two column of a table, i.e. written into a generated file: %d)' % (len(wr), sum(1 for x in wr if x[11])))
            print('  COLUMN TWO, the script CLOSES (built, standard axioms): %d   (taking hl1/hl2/hlib: %d; TAKING THE LINK OF A CALLEE AS A HYPOTHESIS, a named premise: %d%s)' % (
                sum(1 for x in rs if x[5]), sum(1 for x in rs if x[5] and x[8]), len(asm), (' ' + ' '.join(asm)) if asm else ''))
            nclosed = sum(1 for x in rs if x[5])
            print('  COLUMN TWO IN THREE CLASSES, off the headers of the built theorems: PLAIN %d (hypotheses: the door fact, the mode, slots of the context that hold the pill\'s cores or a typed table); WITH A CALLEE\'S LINK as a hypothesis %d%s; WITH ANOTHER NAMED PREMISE, no callee\'s link %d%s'
                  % (nclosed - len(pcal) - len(poth), len(pcal), (': ' + ' '.join(pcal)) if pcal else '', len(poth), (': ' + ', '.join(poth)) if poth else ''))
            if second:
                print('  second statements of a row (`ARM@TAG` in a layer-two list: the same bell at another mold; NOT arms, in no count): %d, closed %d%s' % (
                    len(second), sum(1 for v in second.values() if v[1] and okbuild), ''.join(' ' + k for k in sorted(second))))
            if multi:
                print('  arms with several bells of one name (`NAME#k` in a layer-two list; the arm is closed when every bell is): %s' % (
                    ' '.join('%s %d/%d' % (v[1], len(v[2]) if okbuild else 0, v[3]) for v in multi.values())))
            if twins:
                print('  names of the Hoon that share the formula of a counted arm and have no entry `row=` (seen in the pill, in no count): %d %s' % (
                    len(twins), ' '.join('%s=%s' % (q.split('/')[-1], twins[q].split('/')[-1]) for q in sorted(twins))))
            bad2 = [x[0] for x in rs if x[5] and x[10] != 'yes']
            if bad2: print('  !! closed but not counted in column one (the count of column one is too strict there): ' + ' '.join(bad2))
            c1 = collections.Counter(x[10].split()[0] for x in rs if x[10] != 'yes')
            print('  no theorem written, by the first cause: ' + ', '.join('%s %d' % kv for kv in sorted(c1.items(), key=lambda kv: -kv[1])))
            mm = collections.Counter(m for x in rs if x[10].startswith('mold ') for m in x[10][5:].split(' | '))
            print('    molds missing (arms naming them): ' + ', '.join('%s %d' % kv for kv in mm.most_common(14)))
            c2 = collections.Counter(x[9].split()[0] for x in wr if not x[5])
            print('  written but not closed, by the first stop found from the dump: ' + ', '.join('%s %d' % kv for kv in sorted(c2.items(), key=lambda kv: -kv[1]))
                  + '   (`ready` = no stop found: the script was tried and does not close, or was not tried)')
            tried = [x[0] for x in wr if not x[5] and x[7]]
            print('    of them with a SPEC entry (tried or prepared): %d %s' % (len(tried), ' '.join(t.split('/')[-1] for t in tried)))
        else:
            print('  layer two generated and built: %d' % sum(1 for x in rs if x[5]))
        if side == 'compiler':
            c = collections.Counter(x[9].split()[0] for x in rs if x[9])
            print('  every arm not closed (whether or not its theorem can be written), by the first stop found from the dump: ' + ', '.join('%s %d' % kv for kv in sorted(c.items(), key=lambda kv: -kv[1])))
            lm = collections.Counter(m for x in rs if x[9].startswith('lib ') for m in x[9].split()[1:])
            print('  library arms asked for, with no standing link in l2gen (callers): ' + ', '.join('%s %d' % kv for kv in lm.most_common(12)))
            fm = collections.Counter(m for x in rs if x[9].startswith('fold ') for m in x[9].split()[1:])
            print('  folds under the gate key that stop an arm first (an entry with `fold=` is what is left; callers): ' + ', '.join('%s %d' % kv for kv in fm.most_common(12)))
    if prem_out:
        # every named hypothesis of every generated theorem of the tables of tables.txt (the arm's own context left out)
        tabs = [l.split()[0] for l in open(os.path.join(l2gen.HERE, 'tables.txt'), encoding='utf8').read(400000).split('\n') if l.count('|') == 2 and not l.startswith('#')]
        with open(prem_out, 'w', encoding='utf8') as f:
            f.write('table\ttheorem\tclass\tname\ttext\n')
            for tb in tabs:
                for th, ps in sorted(premises(tb).items()):
                    for c, n, x in ps: f.write('%s\t%s\t%s\t%s\t%s\n' % (tb, th, c, n, x[:600].replace('\t', ' ')))
    print('layer two, per arm (ms): ' + ', '.join('%s %s' % (x[0], x[6]) for x in rows if x[5]))
    print('the build: ' + ('exit 0' if okbuild else 'FAILED'))

if __name__ == '__main__':
    main()
