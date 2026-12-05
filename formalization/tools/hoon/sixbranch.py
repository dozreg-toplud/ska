#!/usr/bin/env python3
"""Track X9 (2026-12-05, TEST ONLY): WHICH BRANCH of `%6` in `+run` each `%6` node takes, and
which soft calls are made beneath it (K42's four links of `%6` under a `%next` goal:
`linkM_sixLeap` (after `+leap`), `linkM_sixKerf` (`+kerf`), `linkM_sixNextFork` (the fork),
`linkM_sixNextSimple` (no lazy need captured)).

  sixbranch.py IN.hoon OUT.hoon
      an instrumented copy of a library (e.g. the lib.hoon of `sccreal.py OUT --hint --one --reg
      SET`): typed prints, which the parsers of sccreal.py skip (they start with `[%` or are no
      cell), so the dump of the run is the same as without them:
        [%x9six (mug b) mode.gen mono BRANCH]   at the branch the `[%6 *]` case of `+run` takes:
            %leap, %kerf, %fork, %simple (`%next` goal, no lazy need), or the head of the goal
            (%done, %pick) on the same path
        %x9end                                  when that case returns (`=-` around the case)
        [%x9sc kin (mug callee)]                in `+soft-new`: a soft call is made
  sixbranch.py --sum out.txt
      per `%dn` record of the run (index as in the data of `sccreal.py --lean .. --hint --reg`:
      the `%dn` prints in order), the `%6` entries of the record's run (`mode.gen` %run, the
      bell of the record) with a soft call made beneath them, by branch; a `%leap` entry is
      followed by the re-entry of the same node with the goal after `+leap` (`leap>BRANCH`), a
      `%kerf` entry by the re-entry on the register of `+kerf` (`kerf>BRANCH`).
"""
import re
import sys

PATCHES = [
    ('      ::  the parts both branches take from one place of the subject do not\n',
     '      =-  ~&(%x9end -)\n'),
    ('        =^  nex  gen  $(goal gol.u.lep)\n',
     '        ~&  [%x9six (mug b) mode.gen mono %leap]\n'),
    ('          =^  [out=@uwoo pro=@uvre]  gen  (kerf goal)\n',
     '          ~&  [%x9six (mug b) mode.gen mono %kerf]\n'),
    ('        =^  r-cond  gen  re\n',
     '        ~&  [%x9six (mug b) mode.gen mono %fork]\n'),
    ('      =^  [goal-0=^goal goal-1=^goal]  gen\n',
     '      ~&  [%x9six (mug b) mode.gen mono ?:(?=(%next -.goal) %simple -.goal)]\n'),
    ('    gen(soft (~(put by soft.gen) o [kin b rin ned sur o o o pro out aux ~]))\n',
     '    ~&  [%x9sc kin (mug b)]\n'),
]


def patch(src, dst):
    t = open(src).read()
    for anchor, pre in PATCHES:
        assert t.count(anchor) == 1, anchor
        t = t.replace(anchor, pre + anchor)
    open(dst, 'w').write(t)


def atom(s):
    return int(s.replace('.', ''))


def cord(n):
    return n.to_bytes((n.bit_length() + 7) // 8, 'little').decode('latin-1') if n else ''


DN = 0x6e64        # %dn
CASE = 0x65736163  # %case


def summarize(path):
    """Yields (record index, case, bell mug, entries); an entry is [branch, mono, soft calls]."""
    stack = []      # open `%6` entries: dict(bell, mode, mono, br, soft, leap_inner)
    done = []       # closed entries since the last %dn
    cur = None; dep = 0
    case = None; k = 0
    for line in open(path):
        if cur is None:
            s = line.strip()
            m = re.match(r'\[%x9six ([\d.]+) %(\w+) %\.([yn]) %(\w+)\]$', s)
            if m:
                # the re-entry of the same node: `+leap` and `+kerf` run `$` on a new goal first
                inner = bool(stack) and stack[-1]['br'] in ('leap', 'kerf') and not stack[-1]['kids']
                if stack:
                    stack[-1]['kids'] += 1
                stack.append(dict(bell=atom(m.group(1)), mode=m.group(2), mono=m.group(3) == 'y',
                                  br=m.group(4), soft=[], kids=0, inner=inner))
                continue
            m = re.match(r'\[%x9sc %(\w+) ([\d.]+)\]$', s)
            if m:
                for e in stack:
                    e['soft'].append((m.group(1), atom(m.group(2))))
                continue
            if s == '%x9end':
                e = stack.pop()
                done.append(e)
                continue
            if not line.startswith('[') or line.startswith('[%'):
                continue
            cur = ''
        cur += ' ' + line.strip()
        dep += line.count('[') - line.count(']')
        if dep == 0:
            toks = cur.replace('[', ' ').replace(']', ' ').split()
            cur = None
            if not toks:
                continue
            tag = atom(toks[0]) if re.match(r'^[\d.]+$', toks[0]) else None
            if tag == CASE:
                case = cord(atom(toks[1]))
            elif tag == DN:
                b = atom(toks[2])
                mine = [e for e in done if e['bell'] == b and e['mode'] == 'run']
                yield k, case, b, mine
                k += 1
                done = []


def main_sum(path):
    tot = {}
    rows = []
    recs = list(summarize(path))
    # the run prints everything twice (sccreal.py's `records` keeps the first half the same way)
    h = len(recs) // 2
    if h and [(c, b) for _, c, b, _ in recs[:h]] == [(c, b) for _, c, b, _ in recs[h:]]:
        recs = recs[:h]
    for k, case, b, es in recs:
        # entries closed in order of their END; a leap entry closes after its inner re-entry
        nodes = []
        for i, e in enumerate(es):
            if e['inner']:
                continue
            br = e['br']
            if br in ('leap', 'kerf'):
                # the re-entry closes right before the entry (then only `+copy` runs, or nothing)
                br = br + '>' + (es[i - 1]['br'] if i and es[i - 1]['inner'] else '?')
            nodes.append((br, e['mono'], e['soft']))
        nxt = [n for n in nodes if n[0] not in ('done', 'pick')]
        withsoft = [n for n in nxt if n[2]]
        for n in nxt:
            key = (n[0], bool(n[2]))
            tot[key] = tot.get(key, 0) + 1
        rows.append((k, case, b, nodes, withsoft))
    print('# sixbranch.py --sum OUT/out.txt: the run of `sccreal.py OUT --hint --one --reg soft` on the library')
    print('# of `sixbranch.py OUT/lib.hoon OUT/lib6.hoon` (`RUNHOON_LIB=OUT/lib6.hoon runhoonreg.sh OUT/test.hoon`)')
    print('# per record (index of the %dn prints): case, bell mug, the `%6` nodes of its run under a')
    print('# `%next` goal as BRANCH[soft calls made beneath: kin/callee mug] (records with none are left out)')
    for k, case, b, nodes, withsoft in rows:
        nxt = [n for n in nodes if n[0] not in ('done', 'pick')]
        if not nxt:
            continue
        print('%4d %-4s %11d  %s' % (k, case, b, ' '.join(
            '%s%s' % (n[0], '[%s]' % ','.join('%s/%d' % s for s in n[2]) if n[2] else '') for n in nxt)))
    print('# records: %d; with a `%%6` under `%%next`: %d; with one that has a soft call beneath it: %d' % (
        len(rows), sum(1 for r in rows if any(n[0] not in ('done', 'pick') for n in r[3])),
        sum(1 for r in rows if r[4])))
    print('# nodes under %next by branch (all / with a soft call beneath):')
    for br in sorted({k[0] for k in tot}):
        print('#   %-12s %4d / %d' % (br, tot.get((br, False), 0) + tot.get((br, True), 0), tot.get((br, True), 0)))
    print('# records with a soft call beneath a `%6` under `%next`, by branch of that node:')
    by = {}
    for k, case, b, nodes, withsoft in rows:
        for br in sorted({n[0] for n in withsoft}):
            by.setdefault(br, []).append(k)
    for br in sorted(by):
        print('#   %-12s %s' % (br, ' '.join(map(str, by[br]))))


if __name__ == '__main__':
    if sys.argv[1] == '--sum':
        main_sum(sys.argv[2])
    else:
        patch(sys.argv[1], sys.argv[2])
