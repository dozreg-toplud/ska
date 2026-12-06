#!/usr/bin/env python3
"""capmeetsum.py (track X18, 2026-12-06, TEST ONLY): counts of the prints of capmeet.py's library.

  capmeetsum.py OUT.txt [--first] [--examples N]
      OUT.txt: the output of runhoon.sh / runhoonreg.sh (two evaluations: --first keeps the
      prints up to the first [%x6fin ..] / %all-done) or a bench log.
"""
import re
import sys
from collections import Counter, defaultdict

CROW = re.compile(r"\[([\d.]+) ([\d.]+) %(n|t) %(\w+) %(\w+) %(\w+) (~\[[^\]]*\]|~)\]")
ROW = re.compile(r"\[([\d.]+) %(a|b) %(cell|both) %(split|none|this|above) %\.(y|n) ([\d.]+) ([\d.]+)\]")
TOK = re.compile(r'\[|\]|[^\s\[\]]+')


def parse(s):
    """a printed noun as nested lists (a tuple [a b c] is a list of 3; faces dropped)"""
    toks = TOK.findall(s)
    pos = 0

    def item():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == '[':
            out = []
            while toks[pos] != ']':
                out.append(item())
            pos += 1
            return out
        t = re.sub(r'^[a-z][a-z0-9-]*=', '', t)
        if t == '':
            return item()
        return t
    return item()


def records(path, first):
    """prints, one per record (a pretty-printed noun may span lines)"""
    ls, cur, dep = [], None, 0
    for l in open(path, errors='replace').read().replace('\r', '\n').split('\n'):
        if cur is None:
            if not l.startswith('['):
                if first and l.strip() == '%all-done' and ls:
                    break
                continue
            cur = ''
        cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep <= 0:
            r = ' '.join(cur.split()).replace('[ ', '[')
            ls.append(r)
            cur, dep = None, 0
            if first and r.startswith('[%x6fin'):
                break
    return ls


def num(t):
    return int(t.replace('.', ''))


def main(a):
    path = a[0]
    first = '--first' in a
    nex = int(a[a.index('--examples') + 1]) if '--examples' in a else 5
    recs = records(path, first)
    C = Counter()
    caps = Counter()      # (regs bucket, single, cel)
    capregs = []
    orig_caps = Counter()
    orig_unk = Counter()
    spl_max = Counter()
    capctx = Counter()
    capsplit = []
    info = {}
    stack = []
    meets = Counter()
    meet_ex = []
    bn_n = Counter()
    coll = Counter()
    coll_ex = []
    dhits = []
    ctx = None
    case = None
    mems = set()
    for r in recs:
        if r.startswith('[%case') or r.startswith('[1.702.060.387 '):
            c = parse(r)[1]
            if c[0].isdigit():
                v = num(c)
                c = v.to_bytes((v.bit_length() + 7) // 8, 'little').decode('latin1')
            case = c
            continue
        if not r.startswith('[%x18'):
            continue
        n = parse(r)
        tag = n[0]
        C[tag] += 1
        # members nest (a callee is compiled during the run of its caller): the events of a
        # member lie between its %x18m and its %x18f, outside the members nested in between
        if tag == '%x18m':
            stack.append((case, n[1]))
            ctx = stack[-1]
            mems.add(ctx)
            if len(n) > 2:
                info[n[1]] = r[len('[%x18m '):][:300]
        elif tag == '%x18f':
            ctx = (case, n[1])
            if ctx in stack:
                while stack and stack.pop() != ctx:
                    pass
        elif stack and tag != '%x18d':
            ctx = stack[-1]
        if tag in ('%x18m', '%x18f'):
            pass
        elif tag == '%x18a':
            regs, single, cel = num(n[1]), n[2], n[3]
            capregs.append(regs)
            caps[(single, cel)] += 1
        elif tag == '%x18o':
            for m in re.finditer(r'\[%cap axe=[\d.]+ regs=([\d.]+) single=%(\w)\]', r):
                orig_caps[m.group(2)] += 1
            for m in re.finditer(r'\[%unk axe=[\d.]+ less=%\.(\w)\]', r):
                orig_unk['less ' + ('&' if m.group(1) == 'y' else '|')] += 1
            sp = [num(m.group(1)) for m in re.finditer(r'\[%spl axe=[\d.]+ regs=([\d.]+)\]', r)]
            if sp and '%cap' not in r:
                spl_max[max(sp)] += 1
        elif tag == '%x18b':
            for m in ROW.finditer(r):
                axe, side, kind, twin, incap, bn, oregs = m.groups()
                fromcap = twin in ('split', 'none')
                meets[(side, kind, 'cap' if fromcap else 'nocap:' + twin, 'bn>0' if num(bn) > 0 else 'bn=0')] += 1
                if fromcap:
                    meet_ex.append((num(oregs), ctx, r))
        elif tag == '%x18c':
            for m in CROW.finditer(r):
                axe, regs, single, sure, fix, res, oth = m.groups()
                ok = tuple(sorted(set(re.findall(r'%(\w+)', oth))))
                capctx[(single, 'sure ' + sure, 'fix ' + fix, 'result ' + res, 'others ' + '/'.join(ok))] += 1
                if 'split' in ok:
                    capsplit.append((ctx, r))
        elif tag == '%x18n':
            bn_n[num(n[1])] += 1
        elif tag == '%x18k':
            forks, bn = num(n[1]), num(n[2])
            coll['all'] += 1
            coll['forks>0'] += forks > 0
            coll['bn>0'] += bn > 0
            if bn > 0:
                coll_ex.append((len(r), ctx, r))
        elif tag == '%x18d':
            dhits.append((ctx, r))
    print('file %s: %d prints (%s)' % (path, len(recs), ', '.join('%s %d' % kv for kv in sorted(C.items()))))
    print('members at %%done: %d' % len(mems))
    print('(a) split-max caps of +msg-need-ord (memo misses): %d; by (single side, every split node under a cell of less): %s'
          % (sum(caps.values()), dict(caps)))
    if capregs:
        cr = Counter(capregs)
        print('    registers of the capped split: min %d, max %d, histogram %s'
              % (min(capregs), max(capregs), sorted(cr.items())[:20]))
    print('(a) caps inside the MSG of a step of +inter2-orig (the collapse that feeds +coerce-lazy): %d %s; '
          'skeleton unknown there (less an atom under a split): %d %s'
          % (sum(orig_caps.values()), dict(orig_caps), sum(orig_unk.values()), dict(orig_unk)))
    print('(a) steps of +inter2-orig with no cap whose MSG splits a known skeleton, by the largest split (registers): %s'
          % sorted(spl_max.items()))
    print('(a) the caps of +inter2-orig steps by (single side, sure.intr, the level fix, the level result, the other steps\' MSGs) at the capped axis:')
    for k, v in sorted(capctx.items(), key=lambda kv: -kv[1]):
        print('      %5d  %s' % (v, ', '.join(k)))
    print('    caps where another step\'s MSG splits the capped axis: %d' % len(capsplit))
    for c, r in capsplit[:nex]:
        print('      %s %s' % (c, r[:400]))
        print('        member %s' % info.get(c[1] if c else None))
    print('(b) meets of %%this with a cell/%%both in +uni-need-ord of +inter2-orig: %d; by (side, other, origin, bn): %s'
          % (sum(meets.values()), dict(meets)))
    print('(c) +shape-collapse results: %d, with forks %d, holding a %%both with a %%none part %d; '
          '+inter2-orig results (any level) with such a %%both: %d'
          % (coll['all'], coll['forks>0'], coll['bn>0'], sum(bn_n.values())))
    print('(d) hits of the new sure-loop paths (crashes of the unpatched compiler): %d' % len(dhits))
    for c, r in dhits[:nex]:
        print('    %s %s' % (c, r[:400]))
        print('        member %s' % info.get(c[1] if c else None))
    if meet_ex:
        print('smallest meets whose %this came from a cap:')
        for o, c, r in sorted(meet_ex, key=lambda x: (len(x[2]), x[0]))[:nex]:
            print('    %s %s' % (c, r[:600]))
    if coll_ex:
        print('smallest collapse results with a %both with a %none part:')
        for o, c, r in sorted(coll_ex)[:nex]:
            print('    %s %s' % (c, r[:600]))
            print('        member %s' % info.get(c[1] if c else None))
        fk = [x for x in coll_ex if not x[2].startswith('[%x18k 0 ')]
        print('smallest such results of a collapse with forks (of %d):' % len(fk))
        for o, c, r in sorted(fk)[:nex]:
            print('    %s %s' % (c, r[:600]))
            print('        member %s' % info.get(c[1] if c else None))


if __name__ == '__main__':
    main(sys.argv[1:])
