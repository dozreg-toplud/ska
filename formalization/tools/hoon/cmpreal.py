#!/usr/bin/env python3
"""cmpreal.py DIR [REFDIR] [--allow FILE] [--suffix _two]

The comparison of a round's real-Hoon driver outputs (DIR/out_*.txt, written by the runner `run.sh`) with the
outputs of the same names of the round before (REFDIR), AND THE JUDGE OF THE FLAGS (track RN1, run 41, 2026-12-23,
ordered by the coordinator after the seventh Hoon round).

Why the judge: until this script the comparison of every round was text against the text of the round before, and
nothing read the flag `%same` (`=(ref got)`, the tone of `+mink` against the tone of the compiled code; 0 is yes).
`W52_roundOff` and `W55_roundOff` (bake off) printed `%same 1` at the subject `[[1 2] 3]` since their first run
(`f40/round`, 2026-12-22): the defect that the seventh Hoon round repairs (the head of the trap rebuilt on the cold
path of a deferred `%mean`).  A 1 that stands compares as "same text", and a first run has no reference at all.

1. THE TEXT.  An output is WHOLE when the runner's line is `runner: ENDED by itself` (both passes of the probe);
   else the runner stopped it at the end of the first pass (`u3n  first`).  Where both outputs are whole the whole
   text is compared, else the text up to the end of the first pass; always without the timing lines (` took `, `took `,
   `probe sample`) and the runner's lines.  The kind of each comparison is printed and counted: "same on both
   passes" and "same on the first pass" are different results.  The reference of an output `NAME_base` or
   `NAME_baseOff` (the library before the round) is `NAME_round` / `NAME_roundOff` of REFDIR.  With --suffix S an output DIR/out_NAME<S>.txt (a
   rerun) replaces DIR/out_NAME.txt.
2. THE FLAGS, in every output of DIR, with or without a reference.  A record is `[%sub SUBJECT .. %same F]` (the
   drivers of track RN1), `[%r NAME INDEX %same F]`, or `[%case NAME %sameframes F]` (the drivers of track FIN):
   any bracket group that ends in the flag; its subject is the text between `%sub` and `%ref`, or the whole text in
   front of the flag.  An optional rendered flag is
   the record `[%mooksame F]` right after it (`=((mook ref) gom)`, `gom` the product of `eval-mook` on the
   compiled tone).  THE JUDGED FLAG IS THE RENDERED ONE where the driver prints it: a rendered 1 is BAD, always.
   A raw 1 with no rendered flag is BAD unless a line of the allow-list names it (output name as a regular
   expression, the subject text, the reason).  Any other `%same 1` in the text that is not such a record is BAD
   too ("unparsed").
Exit 1 when an output differs from its reference or a flag is BAD.
"""
import sys, os, re, glob

def dots(n):
    return f"{n:,}".replace(',', '.')
def cord(s):
    return dots(int.from_bytes(s.encode(), 'little'))
SUB, REF, SAME, SAMEF, MOOK, CASE = (cord(x) for x in ('sub', 'ref', 'same', 'sameframes', 'mooksame', 'case'))
E = re.escape

def rd(p):
    return open(p, errors='replace').read()
def lines(t):
    return [l for l in t.split('\n') if ' took ' not in l and not l.startswith('took ') and 'probe sample' not in l
            and not l.startswith('runner:')]
def whole(t):
    return 'runner: ENDED by itself' in t
def first(t):
    return t.split('u3n  first')[0]

FLAG = re.compile(r' (' + E(SAME) + r'|' + E(SAMEF) + r') ([01])\]')
REN = re.compile(r' ?\[' + E(MOOK) + r' ([01])\]')
ANY1 = re.compile(r'(?:' + E(SAME) + r'|' + E(SAMEF) + r'|' + E(MOOK) + r') 1\]')

def flags(t):
    """the records of the text: (subject, raw, rendered or None), and the count of flags 1 outside any record.
    A record is the bracket group that ENDS in the flag (found by counting brackets backwards from the flag)."""
    s = ' '.join(t.split())
    recs = []; covered = 0
    for m in FLAG.finditer(s):
        depth = 1; i = m.start()
        while i > 0 and depth > 0:
            i -= 1
            if s[i] == ']': depth += 1
            elif s[i] == '[': depth -= 1
        if depth:
            continue
        body = s[i + 1:m.start()]
        if body.startswith(SUB + ' ') and (' ' + REF + ' ') in body:
            body = body[len(SUB) + 1:body.index(' ' + REF + ' ')]
        r = REN.match(s, m.end())
        recs.append((body, m.group(2), r.group(1) if r else None))
        covered += (m.group(2) == '1') + (1 if r and r.group(1) == '1' else 0)
    return recs, len(ANY1.findall(s)) - covered

def refname(n):
    """the reference of a `base` output (the library before the round) is the `round` output of the round before"""
    return re.sub(r'_base(Off)?$', r'_round\1', n)

def main():
    a = sys.argv[1:]
    allow_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'same-allow.txt'); suffix = None
    while '--allow' in a:
        i = a.index('--allow'); allow_file = a[i + 1]; del a[i:i + 2]
    while '--suffix' in a:
        i = a.index('--suffix'); suffix = a[i + 1]; del a[i:i + 2]
    d = a[0]; refd = a[1] if len(a) > 1 else None
    allow = []
    for l in open(allow_file):
        if l.strip() and not l.startswith('#'):
            p = l.rstrip('\n').split('\t')
            allow.append((re.compile(p[0]), p[1], p[2]))
    names = sorted(os.path.basename(f)[4:-4] for f in glob.glob(os.path.join(d, 'out_*.txt')))
    if suffix:
        names = [n for n in names if not n.endswith(suffix)]
    cnt = {}; bad = []; differ = []; allowed = 0; rendered_ok = 0; nrec = 0
    for n in names:
        f = os.path.join(d, 'out_' + n + '.txt')
        if suffix and os.path.exists(os.path.join(d, 'out_' + n + suffix + '.txt')):
            f = os.path.join(d, 'out_' + n + suffix + '.txt')
        t = rd(f)
        # 1. the text
        if refd is None:
            k = 'no reference given'
        elif not os.path.exists(os.path.join(refd, 'out_' + refname(n) + '.txt')):
            k = 'NO REFERENCE of this name'
        else:
            r = rd(os.path.join(refd, 'out_' + refname(n) + '.txt'))
            if whole(t) and whole(r):
                x, y, k = lines(t), lines(r), 'both passes'
            else:
                x, y, k = lines(first(t)), lines(first(r)), 'first pass only'
            if x == y:
                k = 'same on ' + k
            else:
                nd = sum(1 for p, q in zip(x, y) if p != q) + abs(len(x) - len(y))
                differ.append((n, k, nd)); k = 'DIFFER on ' + k
        cnt[k] = cnt.get(k, 0) + 1
        # 2. the flags
        recs, loose = flags(t)
        nrec += len(recs)
        if loose:
            bad.append((n, '(unparsed)', f'{loose} flag(s) 1 outside any record'))
        for sub, raw, ren in recs:
            if ren == '1':
                bad.append((n, sub, 'the RENDERED flag is 1' + ('' if raw == '1' else ' (raw 0)')))
            elif raw == '1' and ren == '0':
                rendered_ok += 1
            elif raw == '1':
                if any(rx.fullmatch(n) and s == sub for rx, s, _ in allow):
                    allowed += 1
                else:
                    bad.append((n, sub, 'raw flag 1, no rendered flag, not in the allow-list'))
    print(f'{len(names)} outputs of {d}' + (f' against {refd}' if refd else ''))
    for k in sorted(cnt):
        print(f'  {k}: {cnt[k]}')
    for x in differ:
        print('  DIFFER', x)
    print(f'flags: {nrec} records read; raw 1 with rendered 0: {rendered_ok}; raw 1 in the allow-list '
          f'({os.path.basename(allow_file)}): {allowed}; BAD: {len(bad)}')
    for x in bad:
        print('  BAD', x)
    sys.exit(1 if bad or differ else 0)

if __name__ == '__main__':
    main()
