#!/usr/bin/env python3
"""softaudit.py (track X12, 2026-12-05, TEST ONLY; tally `softaudit.txt`): which forms of `+run` are compiled
under which goal at a NON-EMPTY soft map, in which records of the registered sets.  The hint dumps hold no
goal and only the soft map after the run, so two prints are added to the committed run of a set:

  [%x12r S b mono tag goal fork soft bond]  at the ENTRY of every `+run` (tag: the case of the nomm, `%2`
      split into %ind / %dir / %kat / %kcl (no key, atom key, cell key), `%11` into %hs (atom tag,
      `hint-static`, kept) %ha (other atom) %hd (cell tag, `hint-dynamic`) %hc (other cell); goal: its tag;
      fork / bond: `laz.goal` of a `%next` has one; soft: `soft.gen` is not empty, exact at that node)
  [%x12c S b c mode in-scc key sof sound need-soft hinted-p hinted-q goal mono b-ned b-sur]  at every
      direct `%2` that `+run` does not drop (before the call blocks; a direct `%2` with no `%x12c` after its
      entry is a dropped call, line 3966)

Usage (from formalization/; SET a set of regport.py, DUMP its committed hint dump):
  python3 tools/hoon/sccreal.py OUT --hint --one --reg SET      (soft: then sixbranch.py OUT/lib.hoon OUT/lib6.hoon)
  python3 tools/hoon/softaudit.py --lib OUT/lib.hoon            (in place: the two prints)
  heavy.sh 4G env RUNHOON_LIB=OUT/lib.hoon tools/hoon/runhoonreg.sh OUT/test.hoon 1800 > OUT/out.txt
  python3 tools/hoon/sccreal.py --hint-dump OUT/out.txt [--keep-cases ..] | grep -Ev "^\\[(1664233848|1915892088) "
      must equal DUMP byte for byte (mean: --keep-cases m1,..,m6): the audited compiles ARE the records
  python3 tools/hoon/softaudit.py --sum SET=OUT/out.txt=DATA.lean ..    the table (DATA: the set's data file)

A node goes to its record (case, mug b); the compile kind: `one` (the record's prev is ~: no sweep, the
one-bell `%done`), `mem` (a member of a swept SCC, its `%done` pass), each poked (`p`) or in the driver's
sweep of keys (`k`: every other key of the code table compiled as a root, the table's callees).  Member sweeps
run `+run-shape`, not `+run` (`dedicated-shape-pass` is defined): no record of them.  Prints with mono & (the
whole-subject run of `+compile-unary`) belong to no record and are counted apart."""
import re, sys
from collections import defaultdict
A_RUN = '''  ++  run
    ~%  %comp-run  ..ride  ~
    |=  [mono=? =nomm =goal region=(list @uxid) sup=(unit nomm)]
    |^  ^-  [next _gen]
'''
P_RUN = '''    ~&  ^-  *
        :*  %x12r  (mug scc)  (mug b)  mono
            ?+  nomm  ?@(-.nomm -.nomm %cons)
              [%2 *]   ?~(info.nomm %ind ?~(k.u.info.nomm %dir ?@(u.k.u.info.nomm %kat %kcl)))
              [%11 *]  ?@(p.nomm ?:(?=(hint-static p.nomm) %hs %ha) ?:(?=(hint-dynamic p.p.nomm) %hd %hc))
            ==
            -.goal
            ?.(?=(%next -.goal) | ?=(^ fork.laz.goal))
            ?=(^ soft.gen)
            ?.(?=(%next -.goal) | ?=(^ bond.laz.goal))
        ==
'''
A_CALL = '      =^  call-blocks=$@(@uwoo [opt=@uwoo pes=[sub=@uvre o=@uwoo]])  gen\n'
P_CALL = '''      ~&  ^-  *
          :*  %x12c  (mug scc)  (mug b)  (mug b-callee)  mode.gen
              (~(has in scc) b-callee)
              ?~(key 0 ?@(u.key 1 2))
              sof
              (sound (made p.nomm sup) b-ned)
              (need-soft b-ned b-sur less.b-callee)
              (hinted p.nomm code.long-ska)
              (hinted q.nomm code.long-ska)
              -.goal
              mono
              b-ned
              b-sur
          ==
'''
def lib(path):
    s = open(path).read()
    assert s.count(A_RUN) == 1 and s.count(A_CALL) == 1
    s = s.replace(A_RUN, A_RUN + P_RUN).replace(A_CALL, P_CALL + A_CALL)
    open(path, 'w').write(s)
def atom(s): return int.from_bytes(s.encode(), 'little')
def cord(n):
    s = b''
    while n: s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')
def flat(l):
    # the first atoms of a print, as ints (enough for the fields; needs and nouns are not read)
    return [int(x.replace('.', '')) if x not in ('~',) else 0 for x in re.findall(r'[0-9.]+|~', l)]
TR, TC, TCASE = atom('x12r'), atom('x12c'), atom('case')
def prints(path):
    cur = None; dep = 0
    for l in open(path):
        if cur is None:
            if not l.startswith('['): continue
            cur = []
        cur.append(l.strip()); dep += l.count('[') - l.count(']')
        if dep == 0:
            yield ' '.join(cur); cur = None
def recs(path):
    t = open(path).read()
    bl = re.split(r'\ndef r(\d+) : DoneRec where\n', t)
    out = {}
    for i in range(1, len(bl), 2):
        f = dict(re.findall(r'^  (cs|b|prev) := (.*)$', bl[i + 1], re.M))
        cs, b = f['cs'].strip('"'), int(f['b'])
        assert (cs, b) not in out, ('two records', cs, b)
        out[(cs, b)] = 'one' if f['prev'] == '"0"' else 'mem'
    return out
GOALS = ('done', 'pick', 'next-fork', 'next')
KINDS = ('one-p', 'one-k', 'mem-p', 'mem-k')
def form_of(tag):
    if isinstance(tag, int) and tag < 13: return '%%%d' % tag
    return {'cons': 'cons', 'mean': '%mean', 'ind': '%2 ind', 'dir': '%2 dir', 'kat': '%2 key@', 'kcl': '%2 key^',
            'hs': '%11 atom kept', 'ha': '%11 atom other', 'hd': '%11 cell dyn', 'hc': '%11 cell other'}.get(cord(tag), cord(tag))
def tally(name, out, data):
    R = recs(data)
    cell = defaultdict(set); nodes = defaultdict(int); mono = 0; missing = set(); seen = set()
    case = None; pend = {}; boots = 0  # (case, S, b) -> the pending direct %2 node waiting for its x12c
    def put(key, rid):
        cell[key].add(rid); nodes[key] += 1
    def close(k):
        p = pend.pop(k, None)
        if p is not None:
            f, g, s, rid = p
            put((f + ' dropped', g, s, kind(rid)), rid)
    def kind(rid):
        return R[rid] + '-' + ('k' if rid[0].startswith('k') and rid[0][1:].isdigit() else 'p')
    for l in prints(out):
        h = l[1:].lstrip().split(' ')[0].replace('.', '')
        if not h.isdigit(): continue
        h = int(h)
        if h == TCASE:
            for k in list(pend): close(k)
            v = flat(l); case = cord(v[1])
            if case == 'boot':
                boots += 1
                if boots == 2: break  # the run's second evaluation (runhoon evaluates twice)
            continue
        if h not in (TR, TC): continue
        v = flat(l)
        if h == TR:
            _, S, b, mn, tag, goal, fork, soft, bond = v[:9]
            k = (case, S, b)
            if k in pend: close(k)
            if mn == 0:  # mono & : +compile-unary's whole-subject run
                mono += 1; continue
            rid = (case, b)
            if rid not in R: missing.add(rid); continue
            seen.add(rid)
            g = cord(goal); g = 'next-fork' if g == 'next' and fork == 0 else g
            s = 'soft' if soft == 0 else 'empty'
            f = form_of(tag)
            if f in ('%2 dir', '%2 key@', '%2 key^'):
                pend[k] = (f, g, s, rid)
            else:
                put((f, g, s, kind(rid)), rid)
        else:
            _, S, b, c, mode, insc, key, sof = v[:8]
            k = (case, S, b)
            p = pend.pop(k, None)
            if p is None: continue  # a call of the mono run
            f, g, s, rid = p
            if f == '%2 dir':
                f = f + (' soft' if sof == 0 else ' hard') + (' member' if insc == 0 else '')
            put((f + (' tail' if g == 'done' else ''), g, s, kind(rid)), rid)
    for k in list(pend): close(k)
    return cell, nodes, mono, missing, seen, R
def main(args):
    allc = defaultdict(set); alln = defaultdict(int)
    for a in args:
        name, out, data = a.split('=')
        cell, nodes, mono, missing, seen, R = tally(name, out, data)
        print('== %s: records %d, records seen in the prints %d, prints of no record %d (mono & runs: %d nodes)' % (
            name, len(R), len(seen), len(missing), mono))
        for k, v in cell.items():
            allc[k] |= {(name,) + r for r in v}; alln[k] += nodes[k]
    forms = sorted({k[0] for k in allc}, key=lambda f: (f.split(' ')[0], f))
    print('\nrecords (nodes) per form x goal x kind, SOFT MAP NON-EMPTY | at an empty soft map (all kinds)')
    print('%-34s %-9s ' % ('form', 'goal') + ' '.join('%11s' % k for k in KINDS) + ' | %11s' % 'empty')
    zeros = []
    for f in forms:
        for g in GOALS:
            row = [(len(allc.get((f, g, 'soft', k), ())), alln.get((f, g, 'soft', k), 0)) for k in KINDS]
            emp = sum(len(allc.get((f, g, 'empty', k), ())) for k in KINDS)
            empn = sum(alln.get((f, g, 'empty', k), 0) for k in KINDS)
            if not any(r for r, _ in row) and not emp: continue
            print('%-34s %-9s ' % (f, g) + ' '.join('%11s' % ('%d (%d)' % rn) for rn in row) + ' | %11s' % ('%d (%d)' % (emp, empn)))
            if not any(r for r, _ in row): zeros.append((f, g, emp))
    print('\nZERO at a non-empty soft map (in every kind), occurring at an empty one:')
    for z in zeros: print('  %-34s %-9s (empty: %d records)' % z)
if __name__ == '__main__':
    if sys.argv[1:2] == ['--lib']:
        lib(sys.argv[2])
    elif sys.argv[1:2] == ['--sum']:
        main(sys.argv[2:])
    else:
        sys.exit(__doc__)
