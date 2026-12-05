#!/usr/bin/env python3
"""sweepaudit.py (track X13, 2026-12-05, TEST ONLY; tally `sweepaudit.txt`): the SWEEPS of the registered sets
(`+run-shape` in the `%may` / `%must` compiles of `member`) as data for the sweep guards, and which case of
`+run-shape` is compiled under which goal at an empty / NON-EMPTY soft set (`sofs.gen`), per sweep and SCC size.

The run of a set is the committed hint run (`sccreal.py OUT --hint --one --reg SET`) with `--shape-lib`, whose
prints `[%sm ..]` / `[%sp ..]` are the sweep compiles (README Gaps 21.18); `--prep` takes out of the driver the
code table printed after EACH case (`--shape-lib`'s; with `--reg` it would print the boot's entries, the nomm of
hoon.hoon's batteries): the code table printed once at the end (`--hint`) serves every case.

  python3 tools/hoon/sccreal.py OUT --hint --one --reg SET --shape-lib   (soft: sixbranch.py OUT/lib.hoon OUT/lib6.hoon)
  python3 tools/hoon/sweepaudit.py --prep OUT                          (the driver without the per-case code print)
  [python3 tools/hoon/sweepaudit.py --lib OUT/lib.hoon]                 (the audit: the prints below, in place)
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon tools/hoon/runhoonreg.sh OUT/test.hoon 1800 > OUT/out.txt
  python3 tools/hoon/sweepaudit.py --split OUT/out.txt OUT [--keep-cases a,b]
      writes OUT/hint.txt (the hint dump: must equal the set's committed hint dump byte for byte, so the sweeps
      are those of the committed records) and OUT/shape.txt (the shape dump: `case`, `sm`, `sp` records and, per
      case, the entries of the final code table its sweep compiles reach); with --lib in the run, OUT/shape.txt
      must equal the committed shape dump (the audit prints change nothing)
  python3 tools/hoon/sccreal.py --shape-lean OUT/shape.txt --hint --rep --ns NAME > checks/Ska/...Data.lean
  python3 tools/hoon/sweepaudit.py --sum SET=OUT/out.txt=DUMP ..        the table (DUMP the committed shape dump)

The audit prints (`--lib`):
  [%x13r S b size tag goal fork bond soft]  at the ENTRY of every `+run-shape` (size: of the SCC; tag: the case
      of the nomm, `%0` as %z0 %z1 %zx (axis 0, 1, other), `%2` as %ind / %dir, `%3` as %t3n (`%next` at a
      need equivalent to none: the goal kept) / %t3, `%6` by its branch (%s6l `+laze-leaps`, %s6p the plain
      one (`%done`, `%pick`, or `%next` at no need), the kerf by its first true test %s6w (both branches
      whole) %s6t (this-only) %s6b (big) %s6s (soft-fork), %s6f `+laze-branch`), `%11` as %hs (atom tag,
      `hint-static`) %ha (other atom) %hd (`hint-dynamic`) %hcs / %hc (other cell, `+safe-nomm` / not);
      goal: its tag; fork / bond: `laz.goal` of a `%next` has one; soft: `sofs.gen` is not empty)
  [%x13d S b c drop member shaped compiled hot key safe]  at a direct `%2`, after its formula's laze (drop:
      the call is dropped; member: in the SCC; shaped: `map-local` has it; compiled: `nary.cache` has it
      before `+callee-need`; hot: a hot jet; key 0 / 1 / 2: none, atom, cell; safe: `+safe-fol-fol`)
  [%x13s S b sof sound]  at that `%2` when not dropped, before its test (`sof` the test itself; `sound`
      asked only when the key is `~`, else 2)
  [%x13m S b konst sound]  at a `%mean`, before the laze of its trap's argument
  [%x13w S counter]  at each `%must` sweep of the loop of `+compile-scc-in`
A node goes to the next `%sm` record of its (case, S, b); the record's sweep: `may`, `must1` (counter 0),
`mustN` (later), and its SCC size `1` (one member: it calls itself) or `n`."""
import os, re, sys
from collections import defaultdict
D = os.path.dirname(os.path.abspath(__file__))


def atom(s): return int.from_bytes(s.encode(), 'little')


def cord(n):
    s = b''
    while n: s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


# ---- --prep: the driver without the per-case code print
CODE_CASE = ('~&  ^-  *\n    :-  %code\n    %+  turn  ~(tap by code.long-ska.state)\n'
             '    |=([k=bell v=code-entry] [k nomm.v pure.v])\n')


def prep(out):
    p = os.path.join(out, 'test.hoon')
    t = open(p).read()
    assert t.count(CODE_CASE) == 2, t.count(CODE_CASE)  # in the cases and in the sweep of keys
    open(p, 'w').write(t.replace(CODE_CASE, ''))


# ---- --lib: the audit prints
P_RUN = '''    ~&  ^-  *
        :*  %x13r  (mug scc)  (mug b)  ~(wyt in scc)
            ?+  nomm  ?@(-.nomm -.nomm %cons)
              [%0 *]   ?:(=(0 p.nomm) %z0 ?:(=(1 p.nomm) %z1 %zx))
              [%2 *]   ?~(info.nomm %ind %dir)
              [%3 *]   ?:(&(?=(%next -.goal) (laze-none-equivalent laz.goal)) %t3n %t3)
              [%6 *]
                ?:  ?&  ?=(%next -.goal)
                        ?=(^ (laze-leaps laz.goal q.nomm r.nomm))
                    ==
                  %s6l
                ?.  ?&  ?=(%next -.goal)
                        !(laze-none-equivalent laz.goal(sure *sure-ordered))
                    ==
                  %s6p
                ?:  &((whole q.nomm) (whole r.nomm))  %s6w
                ?:  (laze-this-only laz.goal)  %s6t
                ?:  (laze-big laz.goal)  %s6b
                ?:  (laze-soft-fork laz.goal q.nomm r.nomm)  %s6s
                %s6f
              [%11 *]
                ?@  p.nomm  ?:(?=(hint-static p.nomm) %hs %ha)
                ?:  ?=(hint-dynamic p.p.nomm)  %hd
                ?:((safe-nomm q.p.nomm) %hcs %hc)
            ==
            -.goal
            ?.(?=(%next -.goal) | ?=(^ fork.laz.goal))
            ?.(?=(%next -.goal) | ?=(^ bond.laz.goal))
            ?=(^ sofs.gen)
        ==
'''
A_SUB = '      =^  l-sub  gen\n        ?:  drop  $(nomm p.nomm, goal [%next none])\n'
P_SUB = '''      ~&  ^-  *
          :*  %x13d  (mug scc)  (mug b)  (mug b-callee)  drop
              (~(has in scc) b-callee)
              (~(has by map-local) b-callee)
              (~(has by nary.cache.gen) b-callee)
              ?=(^ (biff (~(get by call.cole.jets.long-ska) b-callee) ~(get by jets-hot)))
              ?~(k.u.info.nomm 0 ?@(u.k.u.info.nomm 1 2))
              (safe-fol-fol q.nomm)
          ==
'''
A_SOF = '        ?.  ?&  ?=(~ k.u.info.nomm)\n                !(sound (made p.nomm sup) ned)\n'
P_SOF = '''        ~&  ^-  *
            :*  %x13s  (mug scc)  (mug b)
                ?&  ?=(~ k.u.info.nomm)
                    !(sound (made p.nomm sup) ned)
                    ?|  (need-soft ned sur less.b-callee)
                        (hinted p.nomm code.long-ska)
                        (hinted q.nomm code.long-ska)
                    ==
                ==
                ?.(?=(~ k.u.info.nomm) 2 ?:((sound (made p.nomm sup) ned) 0 1))
            ==
'''
A_ARG = '      =^  l-arg=laze  gen\n        ?:  (sound p.nomm ned)  [[[ned ~] ~ ~] gen]\n'
P_ARG = '''      ~&  ^-  *
          :*  %x13m  (mug scc)  (mug b)
              ?=(^ (mean-konst b.nomm k.nomm))
              (sound p.nomm ned)
          ==
'''
A_LOOP = '  =*  sweep-loop  $\n  =/  res\n'
P_LOOP = '  ~&  ^-(* [%x13w (mug scc) counter])\n'


def lib(path):
    s = open(path).read()
    r0 = s.index('\n  ++  run-shape\n')
    r1 = s.index('\n  ++  callee-sure\n')
    rs = s[r0:r1]
    a_rs = '    ?-    nomm\n'
    for a in (a_rs, A_SUB, A_SOF, A_ARG):
        assert rs.count(a) == 1, a
    rs = (rs.replace(a_rs, P_RUN + a_rs).replace(A_SUB, P_SUB + A_SUB)
            .replace(A_SOF, P_SOF + A_SOF).replace(A_ARG, P_ARG + A_ARG))
    s = s[:r0] + rs + s[r1:]
    assert s.count(A_LOOP) == 1
    s = s.replace(A_LOOP, A_LOOP.replace('  =/  res\n', P_LOOP + '  =/  res\n'))
    open(path, 'w').write(s)


# ---- --split: the hint dump and the shape dump of a run
def parse(t):
    """A noun of `sccreal.py`'s `ns` form (atoms in decimal, cells `[h t]`)."""
    st = [[]]
    for tok in re.findall(r'\[|\]|[0-9]+', t):
        if tok == '[':
            st.append([])
        elif tok == ']':
            xs = st.pop()
            n = xs[-1]
            for x in reversed(xs[:-1]):
                n = (x, n)
            st[-1].append(n)
        else:
            st[-1].append(int(tok))
    assert len(st) == 1 and len(st[0]) == 1
    return st[0][0]


def lst(n):
    out = []
    while n != 0:
        out.append(n[0]); n = n[1]
    return out


def ns(n):
    out = []; st = [n]
    while st:
        x = st.pop()
        if isinstance(x, str): out.append(x); continue
        if isinstance(x, tuple):
            out.append('['); st.append(']'); st.append(x[1]); st.append(' '); st.append(x[0])
        else:
            out.append(str(x))
    return ''.join(out)


def callees_fn():
    """`sccreal.py`'s `callees` (the direct callees of a nomm, with --hint the bell of a `%mean`'s trap), read
    from its text: the reach of a case's code entries is the one its `--shape-lean` computes."""
    src = open(os.path.join(D, 'sccreal.py')).read()
    m = re.search(r'\ndef callees\(nm, acc\):\n(?:    .*\n|\n)+', src)
    env = {'MEANB': True}
    exec(m.group(0), env)
    return env['callees']


T_SM, T_SP, T_CODE, T_CASE = atom('sm'), atom('sp'), atom('code'), atom('case')
T_X13 = {atom(x) for x in ('x13r', 'x13d', 'x13s', 'x13m', 'x13w')}


def split(out, odir, keep):
    import subprocess
    lines = subprocess.run([sys.executable, os.path.join(D, 'sccreal.py'), '--hint-dump', out] +
                           (['--keep-cases', keep] if keep else []),
                           check=True, capture_output=True, text=True).stdout.split('\n')
    lines = [l for l in lines if l]
    tag = lambda l: int(re.match(r'\[([0-9]+)', l).group(1)) if l.startswith('[') else None
    hint = [l for l in lines if tag(l) not in T_X13 | {T_SM, T_SP}]
    open(os.path.join(odir, 'hint.txt'), 'w').write(''.join(l + '\n' for l in hint))
    codes = [l for l in lines if tag(l) == T_CODE]
    assert len(codes) == 1, len(codes)
    tab = {}
    for e in lst(parse(codes[0])[1]):
        tab[e[0]] = e
    callees = callees_fn()
    sh = []; case = None; reach = []; on = keep is None

    def close():
        if case is None: return
        i = 0
        while i < len(reach):
            if reach[i] in tab: callees(tab[reach[i]][1][0], reach)
            i += 1
        sh.append(ns((T_CODE, _list([tab[k] for k in reach if k in tab]))))
    for l in lines:
        t = tag(l)
        if t == T_CASE:
            close()
            case = l; reach = []
            sh.append(l)
        elif t == T_SM:
            n = parse(l)
            callees(n[1][1][1][1][1][0], reach)  # [%sm S b mode bell nomm ..]
            sh.append(l)
        elif t == T_SP:
            sh.append(l)
    close()
    open(os.path.join(odir, 'shape.txt'), 'w').write(''.join(l + '\n' for l in sh))
    print('hint %d lines, shape %d lines (%d sm), code table %d entries' %
          (len(hint), len(sh), sum(1 for l in sh if tag(l) == T_SM), len(tab)))


def _list(xs):
    n = 0
    for x in reversed(xs): n = (x, n)
    return n


# ---- --sum: the tally
def prints(path):
    cur = None; dep = 0
    for l in open(path):
        if cur is None:
            if not l.startswith('['): continue
            cur = []
        cur.append(l.strip()); dep += l.count('[') - l.count(']')
        if dep == 0:
            yield ' '.join(cur); cur = None


def flat(l):
    return [int(x.replace('.', '')) if x != '~' else 0 for x in re.findall(r'[0-9][0-9.]*|~', l)]


FORMS = {'cons': 'cons', 'z0': '%0 ax0', 'z1': '%0 ax1', 'zx': '%0', 'ind': '%2 ind', 'dir': '%2 dir',
         't3n': '%3 next-none', 't3': '%3', 's6l': '%6 leap', 's6p': '%6 plain', 's6w': '%6 kerf whole',
         's6t': '%6 kerf this', 's6b': '%6 kerf big', 's6s': '%6 kerf soft-fork', 's6f': '%6 branch',
         'hs': '%11 atom kept', 'ha': '%11 atom other', 'hd': '%11 cell dyn', 'hcs': '%11 cell safe',
         'hc': '%11 cell other', 'mean': '%mean'}
COLS = ('may-1', 'may-n', 'must1-1', 'must1-n', 'mustN-1', 'mustN-n')
GOALS = ('done', 'pick', 'next')
T_R, T_D, T_S, T_M, T_W = (atom(x) for x in ('x13r', 'x13d', 'x13s', 'x13m', 'x13w'))


def form_of(tag):
    if tag < 13: return '%%%d' % tag
    return FORMS.get(cord(tag), cord(tag))


def callee_kind(insc, shaped, comp, hot):
    if hot == 0: return 'jet'
    if insc == 0: return 'member' if shaped == 0 else 'member-top'
    return 'out' if comp == 0 else 'out-new'


def tally(out):
    recs = []  # per %sm record: (case, S, b, col)
    nodes = []  # (record index, form, goal, soft)
    buf = defaultdict(list); dst = defaultdict(list); mst = defaultdict(list); cnt = {}
    case = None; boots = 0; unres = 0
    for l in prints(out):
        h = l[1:].lstrip().split(' ')[0].replace('.', '')
        if not h.isdigit(): continue
        h = int(h)
        if h == T_CASE:
            case = cord(flat(l)[1])
            if case == 'boot':
                boots += 1
                if boots == 2: break  # runhoon evaluates twice
            continue
        v = flat(l)
        if h == T_W:
            cnt[v[1]] = v[2]
        elif h == T_R:
            _, S, b, size, tag, goal, fork, bond, soft = v[:9]
            k = (case, S, b)
            n = [form_of(tag), cord(goal), 'soft' if soft == 0 else 'empty', size]
            buf[k].append(n)
            if n[0] == '%2 dir': dst[k].append(n)
            if n[0] == '%mean': mst[k].append(n)
        elif h == T_D:
            _, S, b, c, drop, insc, shaped, comp, hot, key, safe = v[:11]
            n = dst[(case, S, b)][-1]
            if drop == 0:
                dst[(case, S, b)].pop(); n[0] = '%2 dir drop'
            elif key == 1:
                n.append('%2 key@ ' + callee_kind(insc, shaped, comp, hot))
            elif key == 2:
                n.append('%2 key^')
            else:
                n.append('%2 dir ' + callee_kind(insc, shaped, comp, hot))
        elif h == T_S:
            _, S, b, sof, snd = v[:5]
            n = dst[(case, S, b)].pop()
            f = n.pop()
            n[0] = f + (' soft' if sof == 0 else ' hard') if f.startswith('%2 dir') else f
        elif h == T_M:
            _, S, b, konst, snd = v[:5]
            n = mst[(case, S, b)].pop()
            n[0] = '%mean ' + ('const' if konst == 0 else 'trap') + (' sound' if snd == 0 else ' soft')
        elif h == T_SM:
            S, b, mode = v[1], v[2], cord(v[3])
            k = (case, S, b)
            assert not dst[k] and not mst[k], ('unresolved', k)
            sw = 'may' if mode == 'may' else ('must1' if cnt[S] == 0 else 'mustN')
            i = len(recs)
            ns_ = buf.pop(k, [])
            size = ns_[0][3] if ns_ else None
            recs.append((case, S, b, sw + '-' + ('1' if size == 1 else 'n')))
            for n in ns_:
                nodes.append((i, n[0], n[1], n[2]))
    left = sum(len(x) for x in buf.values())
    return recs, nodes, left


def main(args):
    allc = defaultdict(set); alln = defaultdict(int); tot = 0
    for a in args:
        name, out, dump = a.split('=')
        recs, nodes, left = tally(out)
        # the records ARE the committed dump's, in its order (s0, s1, .. of the data file)
        com = []; case = None
        for l in open(dump):
            v = flat(l[:200])
            if v[0] == T_CASE: case = cord(v[1])
            elif v[0] == T_SM: com.append((case, v[1], v[2]))
        assert com == [r[:3] for r in recs], (name, 'the records are not those of the dump')
        print('== %s: %d sweep records = the committed dump\'s (%s), %d nodes, nodes of no record %d' % (
            name, len(recs), ' '.join('%s %d' % (c, sum(1 for r in recs if r[3] == c)) for c in COLS), len(nodes), left))
        for i, f, g, s in nodes:
            key = (f, g, s, recs[i][3])
            allc[key].add((name, i)); alln[key] += 1
        tot += len(recs)
    forms = sorted({k[0] for k in allc}, key=lambda f: (f.split(' ')[0], f))
    print('\nrecords (nodes) per form x goal x sweep-size, SOFT SET NON-EMPTY | at an empty soft set (all columns)')
    print('%-32s %-5s ' % ('form', 'goal') + ' '.join('%12s' % c for c in COLS) + ' | %12s' % 'empty')
    zeros = []; part = []
    for f in forms:
        for g in GOALS:
            row = [(len(allc.get((f, g, 'soft', c), ())), alln.get((f, g, 'soft', c), 0)) for c in COLS]
            emp = len(set().union(*(allc.get((f, g, 'empty', c), set()) for c in COLS)))
            empn = sum(alln.get((f, g, 'empty', c), 0) for c in COLS)
            if not any(r for r, _ in row) and not emp: continue
            print('%-32s %-5s ' % (f, g) + ' '.join('%12s' % ('%d (%d)' % rn) for rn in row) +
                  ' | %12s' % ('%d (%d)' % (emp, empn)))
            if not any(r for r, _ in row): zeros.append((f, g, emp))
            else: part.append((f, g, [c for c, (r, _) in zip(COLS, row) if not r]))
    print('\nZERO at a non-empty soft set (in every column), occurring at an empty one:')
    for z in zeros: print('  %-32s %-5s (empty: %d records)' % z)
    print('\nat a non-empty soft set, the columns with no record:')
    for f, g, cs in part: print('  %-32s %-5s %s' % (f, g, ' '.join(cs) or '-'))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--prep']:
        prep(sys.argv[2])
    elif sys.argv[1:2] == ['--lib']:
        lib(sys.argv[2])
    elif sys.argv[1:2] == ['--split']:
        k = sys.argv[sys.argv.index('--keep-cases') + 1] if '--keep-cases' in sys.argv else None
        split(sys.argv[2], sys.argv[3], k)
    elif sys.argv[1:2] == ['--sum']:
        main(sys.argv[2:])
    else:
        sys.exit(__doc__)
