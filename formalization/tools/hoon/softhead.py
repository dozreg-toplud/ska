#!/usr/bin/env python3
"""softhead.py (track X16, 2026-12-06, TEST ONLY): the HEAD of a soft call, executed.

+soft-emit (desk/lib/nock-compilation.hoon) puts the ops of +soft-cut (this function's fetches,
and the moves of the parts the callee takes whole) into the soft call's head block, which runs
BEFORE the bond block (the conses of the callee's arguments).  Where the moved noun is an ATOM
CONSTANT that the callee takes apart and also needs whole, the bond block materializes it
(`%imm`) and the head's `%mov` reads it first (the DefFirst finding of track O12: w2, w3, m6).
This tool scans every soft entry for such reads, runs the raw and the optimized code with a
register file that reports undefined reads, and makes the cases.

  softhead.py --cases OUT.txt NAMES [--gate]   cases for `softrun.py OUTDIR --cases OUT.txt --pre BOOT`
      (regcorpus.py's `hoon` form: `=> ..ride |= s=TYPE => [s=s +>] EXP`, after the boot poke,
      run with runhoonreg.sh; BOOT from `regcorpus.py --softrun-cases hoon X.txt BOOT`; the arm
      is compiled by `!=`, unchecked, as regcorpus.py's drivers do; `--gate`: as a checked gate
      `=> ..ride |= ..`, which some cases fail, `p4`).  NAMES:
      cases of regcorpus.py or of VARIANTS* below, `@SET` (soft mean order call zero finish
      mutsoft sweep never; var var2 var2s var3 the variants), `%SET` a set of softrun.py (its
      case names prefixed `s-`)
  softhead.py --patch OUTDIR [--mugs M,..] [--tot N] [--dump] [--crash]
      from softrun.py's OUTDIR/lib.hoon and ck.hoon: lib-diag.hoon, lib-raw.hoon, ck2.hoon
  heavy.sh 4G env RUNHOON_LIB=OUTDIR/lib-diag.hoon runhoonreg.sh OUTDIR/ck2.hoon SECS > out.txt
  softhead.py --sum out.txt ..        the scan's counts per case (and the BAD entries)
  softhead.py --undef out.txt         the undefined reads that executed
  softrun.py --sum out.txt -v         the runs against +mink, as softrun.py
Output of 2026-12-06: softhead.txt.

lib-diag: softrun.py's library copy plus
  [%xsx callee-mug kin mode n-ops n-tries BAD-OPS BAD-TRIES DEF-READ] in +soft-emit, at every
      soft entry with a requirement, before a block is emitted: mode %none (no tries: the ops in
      the head, the call follows), %last (ops in the head, tries in last), %flag (ops and tries in
      the head), %mean; BAD-OPS / BAD-TRIES the ops / tries that read a register the BOND REGION
      defines (the blocks from the bond block up to last, walked as +soft-free walks them);
      DEF-READ the ops whose result the bond region reads (moving the ops after the bond would
      break those)
  [%xum s d]  +move of +eval-blob from a register with no entry (the library crashes, `got`):
      here d gets `~` and the run goes on
  [%xur r] / [%xun r]  +read of a register with no entry / an entry `~` (the library crashes):
      here the value is 0; --crash: the copy crashes after the print, as the library
lib-raw: lib-diag whose %dire does not run +optimize: the raw straight runs, every callee too
ck2: softrun's driver with a filter of bell mugs (decimal; `--mugs`), a cap on the subjects per
  bell (`--tot`, 0: compile only, the scan), bells and big nouns printed as mugs, and with
  --dump `[%xblk mug %nary|%mono n-args need blocks]` of each form run
"""
import os
import re
import sys

D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)
import regcorpus as R  # noqa: E402
import softrun as S  # noqa: E402


def records(path):
    ls, cur, dep = [], None, 0
    for l in open(path, errors='replace').read().split('\n'):
        if cur is None:
            if l.startswith('['):
                cur, dep = '', 0
            else:
                if l.startswith('%x'): ls.append(l.strip())
                continue
        cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep <= 0:
            ls.append(re.sub(r"\[ ", "[", re.sub(r"\s+", " ", cur.strip()))); cur = None
    k = [i for i, l in enumerate(ls) if l.startswith('[%xdone')]
    if k: ls = ls[:k[0] + 1]
    return ls

def rep(old, new, s, n=1):
    assert s.count(old) == n, (old[:70], s.count(old))
    return s.replace(old, new)



def patch(out, a):
    mugs = a[a.index('--mugs') + 1].split(',') if '--mugs' in a else []
    tot = a[a.index('--tot') + 1] if '--tot' in a else None
    dump = '--dump' in a
    crash = '--crash' in a
    src = open(os.path.join(out, 'lib.hoon')).read()
    SCAN = r'''    ~&  =/  xdef-of
          |=  op=pole
          ^-  (unit @uvre)
          ?+  -.op  ~
            %imm  `d.op
            %mov  `d.op
            %inc  `d.op
            %con  `d.op
            %hed  `d.op
            %tal  `d.op
            %spy  `d.op
            %nok  `d.op
            %cal  `d.op
            %caf  `d.op
            %cam  `d.op
            %csl  `d.op
            %csf  `d.op
            %csm  `d.op
          ==
        =/  xuse
          |=  op=pole
          ^-  (list @uvre)
          =/  all=(list @uvre)  (get-regs op)
          =/  d=(unit @uvre)  (xdef-of op)
          ?~  d  all
          (skip all |=(r=@uvre =(r u.d)))
        =/  xreg=[defs=(set @uvre) uses=(set @uvre)]
          =|  seen=(set @uwoo)
          =|  acc=[defs=(set @uvre) uses=(set @uvre)]
          =/  todo=(list @uwoo)  ~[o]
          |-  ^+  acc
          ?~  todo  acc
          ?:  |(=(last.s i.todo) (~(has in seen) i.todo))  $(todo t.todo)
          =/  bl=blob  (~(got by blocks.gen) i.todo)
          =.  defs.acc  (~(gas in defs.acc) par.bl)
          =.  defs.acc  (~(gas in defs.acc) (murn body.bl xdef-of))
          =.  uses.acc  (~(gas in uses.acc) (zing (turn body.bl xuse)))
          =.  uses.acc  (~(gas in uses.acc) (get-regs fin.bl))
          %=  $
            todo  (weld (turn (get-jmps fin.bl) |=(j=jmp there.j)) t.todo)
            seen  (~(put in seen) i.todo)
          ==
        =/  xdef-t=(set @uvre)
          %-  silt
          ^-  (list @uvre)
          (zing (turn tries |=([q=@ r=@uvre ned=need] (flatten-need ned))))
        :*  %xsx  `@ux`(mug b.s)  kin.s
            ?~(tries %none ?:(?=(%mean kin.s) %mean ?:((soft-free o last.s xdef-t) %last %flag)))
            (lent ops)  (lent tries)
            (skim ops |=(op=pole (lien (xuse op) ~(has in defs.xreg))))
            (skim tries |=([q=@ r=@uvre ned=need] (~(has in defs.xreg) r)))
            (skim ops |=(op=pole ?~(d=(xdef-of op) | (~(has in uses.xreg) u.d))))
        ==
'''
    src = rep('    =/  hed=blob  (~(got by blocks.gen) head.s)\n',
              SCAN + '    =/  hed=blob  (~(got by blocks.gen) head.s)\n', src)

    MOVE_OLD = '''++  move
  |=  [s=@uvre d=@uvre regs=(map @uvre (unit *))]
  (~(put by regs) d (~(got by regs) s))
'''
    MOVE_NEW = '''++  move
  |=  [s=@uvre d=@uvre regs=(map @uvre (unit *))]
  =/  v=(unit (unit *))  (~(get by regs) s)
  ?~  v  ~&  [%xum s d]  %CRASHM%(~(put by regs) d ~)
  (~(put by regs) d u.v)
'''.replace('%CRASHM%', '!!  ' if crash else '')
    READ_OLD = '''++  read
  |=  [r=@uvre regs=(map @uvre (unit *))]
  ^-  *
  =/  v=(unit *)  (~(got by regs) r)
  ?>  ?=(^ v)
  u.v
'''
    READ_NEW = '''++  read
  |=  [r=@uvre regs=(map @uvre (unit *))]
  ^-  *
  =/  v=(unit (unit *))  (~(get by regs) r)
  ?~  v  ~&  [%xur r]  %CRASH%0
  ?~  u.v  ~&  [%xun r]  %CRASH%0
  u.u.v
'''.replace('%CRASH%', '!!  ' if crash else '')
    src = rep(MOVE_OLD, MOVE_NEW, src)
    src = rep(READ_OLD, READ_NEW, src)
    open(os.path.join(out, 'lib-diag.hoon'), 'w').write(src)

    DIRE_OLD = '''      (compiled-nary b.ovo scc)
    ::
    =/  out=straight-out  ~>(%ska (optimize straight))
'''
    DIRE_NEW = '''      (compiled-nary b.ovo scc)
    ::
    =/  out=straight-out  straight
'''
    open(os.path.join(out, 'lib-raw.hoon'), 'w').write(rep(DIRE_OLD, DIRE_NEW, src))

    ck = open(os.path.join(out, 'ck.hoon')).read()
    ml = ' '.join('{:,}'.format(int(m)).replace(',', '.') for m in mugs)
    ck = rep('=/  bad=@ud  0\n',
             '=/  xmugs=(set @)  %s\n=/  bad=@ud  0\n' % ('(silt `(list @)`~[%s])' % ml if mugs else '~'), ck)
    ck = rep('?.  ?=(^ less.b)  $(keys t.keys)\n',
             '?.  ?=(^ less.b)  $(keys t.keys)\n?.  |(=(~ xmugs) (~(has in xmugs) (mug b)))  $(keys t.keys)\n', ck)
    if tot is not None:
        ck = rep('=/  tot=@ud  ?:(=(0 nh) 1 np)\n', '=/  tot=@ud  (min %s ?:(=(0 nh) 1 np))\n' % tot, ck)
    STRIP = '''=/  xbel  |=(a=bell ^-(bell [[| ~] [(mug a) 0]]))
=/  xstrip
  |=  bs=(list [@uwoo blob-out])
  %+  turn  bs
  |=  [o=@uwoo b=blob-out]
  ^-  [@uwoo blob-out]
  :^  o  par.b
    %+  turn  body.b
    |=  p=pole
    ^-  pole
    ?+  -.p  p
      %cal  p(a (xbel a.p))
      %caf  p(a (xbel a.p))
      %cam  p(a (xbel a.p), k (mug k.p))
      %csl  p(a (xbel a.p))
      %csf  p(a (xbel a.p))
      %csm  p(a (xbel a.p), k (mug k.p))
      %hmp  p(a (xbel a.p), f (mug f.p))
      %hme  p(a (xbel a.p), f (mug f.p))
      %hsp  p(f (mug f.p))
      %hse  p(f (mug f.p))
      %hdp  p(f (mug f.p))
      %hde  p(f (mug f.p))
      %hcp  p(n (mug n.p), f (mug f.p))
      %hce  p(n (mug n.p), f (mug f.p))
      %imm  ?:((gth (met 3 (jam n.p)) 64) p(n [%big (mug n.p)]) p)
    ==
  ?+  -.fin.b  fin.b
    %jmp  fin.b(a (xbel a.fin.b))
    %jmf  fin.b(a (xbel a.fin.b))
    %jsp  fin.b(a (xbel a.fin.b))
    %jsf  fin.b(a (xbel a.fin.b))
  ==
'''
    ck = rep('=/  bad=@ud  0\n', STRIP + '=/  bad=@ud  0\n', ck)
    ck = rep('  ~&  [%xdetail ^-(* s) mock=a ska=am]\n',
             '  ~&  [%xdetail ?.(?=([* * *] s) s +<.s) mock=a ska=am]\n', ck)
    ck = rep('  ~&  [%xdetail ^-(* s) ^-(* need.cn) mock=a ska=an]\n',
             '  ~&  [%xdetail ?.(?=([* * *] s) s +<.s) ^-(* need.cn) mock=a ska=an]\n', ck)
    if dump:
        ck = rep('=/  cm=straight-out  p.pm\n',
                 '=/  cm=straight-out  p.pm\n~&  [%xblk `@ux`(mug b) %nary n-args.cn need.cn (xstrip ~(tap by blocks.cn))]\n'
                 '~&  [%xblk `@ux`(mug b) %mono n-args.cm need.cm (xstrip ~(tap by blocks.cm))]\n', ck)
    open(os.path.join(out, 'ck2.hoon'), 'w').write(ck)
    print('wrote', out + '/lib-diag.hoon lib-raw.hoon ck2.hoon')


_T = '[i=@ j=* k=*]'


def lop(hint, body, call='(lop [(dec i.s) j.s k.s])'):
    h = ('        %s\n' % hint) if hint else ''
    return (_T, '=/  lop\n        |=  s=[i=@ j=* k=*]\n' + h + '        ' + body + '\n      ' + call)


W2H = '~>  %foo.[(dec i.s) j.s]'
M6H = '~_  ~>(%slog.[0 leaf+"hi"] [%leaf ~[`@tD`(mug s)]])'
CELL = '[[1 2] 3]'
VARIANTS = {
    # aim 2: the cell constant in place of `5` (the callee's try on it passes)
    'w2c': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s %s, k.s -.j.s))' % CELL),
    'w3c': (_T, '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [~>(%%foo.[j.s i.s] ?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s %s, k.s -.j.s))) k.s]
      (lop [(dec i.s) j.s k.s])''' % CELL),
    'm6c': lop(M6H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s %s, k.s -.j.s))' % CELL),
    # the same with no hint (control: u7 with a cell constant)
    'u7c': lop(None, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s %s, k.s -.j.s))' % CELL),
    # a cell the caller builds from its own parts (the try passes on cells)
    'w2k': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s [k.s 5], k.s -.j.s))'),
    # the callee takes the constant part WHOLE (no try on it); k taken apart on every path
    'wt1': lop(W2H, '?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s [-.k.s 3]))'),
    'wt2': lop(W2H, '?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s k.s))'),
    'wt3': lop(W2H, '?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s [1 2], k.s k.s))'),
    'wt4': lop(W2H, '?:(.=(i.s 9) [-.k.s j.s] $(i.s .+(i.s), j.s 5, k.s -.j.s))'),
    'wt5': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s [5 5], k.s 7))'),
}

W3B = '''=/  lop
        |=  s=[i=@ j=* k=*]
        ^-  *
        [~>(%%foo.[j.s i.s] %s) k.s]
      (lop [(dec i.s) j.s k.s])'''
def w3(body):
    return (_T, W3B % body)
VARIANTS2 = {
    # the passed noun is one the bond block makes and whose cellness is not known
    'f1': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s +.k.s, k.s -.j.s))'),
    'f2': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s -.k.s, k.s -.j.s))'),
    'f3': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s k.s, k.s -.j.s))'),
    'f4': w3('?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s +.k.s, k.s -.j.s))'),
    'f6': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s (dec i.s), k.s -.j.s))'),
    'f7': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s ?:(.=(i.s 3) 5 [[1 2] 3]), k.s -.j.s))'),
    'f9': lop(W2H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s +.k.s, k.s +.k.s))'),
    # the callee takes the constant WHOLE (no try on it), k apart
    'n1': lop(W2H, '?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s -.k.s))'),
    'n3': w3('?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s -.k.s))'),
    'n4': lop(W2H, '?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s +.k.s, k.s -.k.s))'),
}
VARIANTS2SLOW = {
    'f5': lop(M6H, '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s +.k.s, k.s -.j.s))'),
    'n2': lop(M6H, '?:(.=(i.s 9) [j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s -.k.s))'),
}

TRJ = '~_  [%leaf ~[`@tD`(add 48 ?^(j.s 1 j.s))]]'
VARIANTS3 = {
    # the clue reads the WHOLE sample: the bond block conses it, reading the moved register
    'c1': lop('~>  %foo.[(dec i.s) s]', '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))'),
    # the same under a trap that renders j.s: a crash trace shows the value the callee got
    'c2': lop(TRJ + '\n        ~>  %foo.[(dec i.s) s]', '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))'),
    'c3': lop(TRJ + '\n        ~>  %foo.[(dec i.s) j.s]', '?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))'),
}


def cases(names):
    allc = dict(R.CASES)
    for nm, lst in (('soft', R.SOFT_CASES), ('mean', R.MEAN_CASES), ('order', R.ORDER_CASES),
                    ('call', R.CALL_CASES), ('zero', R.ZERO_CASES), ('finish', R.FINISH_CASES),
                    ('mutsoft', R.MUTSOFT_CASES), ('sweep', R.SWEEP_CASES), ('never', R.NEVER_CASES)):
        allc.update(dict(lst))
    allc.update(VARIANTS)
    allc.update(VARIANTS2)
    allc.update(VARIANTS2SLOW)
    allc.update(VARIANTS3)
    sets = {'soft': R.SOFT, 'mean': R.MEAN, 'order': R.ORDER, 'call': R.CALL, 'zero': R.ZERO,
            'finish': R.FINISH, 'mutsoft': R.MUTSOFT, 'sweep': R.SWEEP, 'never': R.NEVER,
            'var': list(VARIANTS), 'var2': list(VARIANTS2), 'var2s': list(VARIANTS2SLOW), 'var3': list(VARIANTS3)}
    ns = []
    pre = ''
    for n in names:
        if n.startswith('%'):
            import re
            pre += re.sub(r'(?m)^      :-  %', '      :-  %s-', S.SETS[n[1:]])
            ns += ['(softrun %s)' % n[1:]]
            continue
        ns += sets[n[1:]] if n.startswith('@') else [n]
    out = pre
    for n in ns:
        if n.startswith('(softrun'):
            continue
        typ, exp = allc[n]
        exp = exp.replace('\n      ', '\n        ')
        if not GATE:
            # regcorpus.py's own form: the arm compiled by `!=` (no type check, as its drivers:
            # `p4` and others do not type-check as gates), the gate noun made by hand
            exp = exp.replace('\n        ', '\n            ')
            out += ('      :-  %%%s\n        =/  xf\n          =>  [0 s=*%s ..ride]\n          !=\n'
                    '          =>  [s=s +>]\n          %s\n        [xf 0 ..ride]\n') % (n, typ, exp)
        else:
            out += '      :-  %%%s\n        =>  ..ride\n        |=  s=%s\n        =>  [s=s +>]\n        %s\n' % (n, typ, exp)
    return out, ns



def summ(paths):
    tot = {}
    rows = []
    for path in paths:
        case = None
        for r in records(path):
            m = re.match(r'\[%xcase %(\S+)\]', r)
            if m:
                case = m.group(1)
                rows.append([case, {}, 0, 0, []])
                continue
            if not r.startswith('[%xsx '):
                continue
            # [%xsx mug kin mode nops ntries BADOPS BADTRIES DEFREAD]
            f = r[len('[%xsx '):].split(' ', 5)
            mug, kin, mode = f[0], f[1], f[2]
            rest = f[5]
            # split the three lists: each is `~` or `[i=.. t=..]`
            lists, i = [], 0
            while len(lists) < 3:
                while rest[i] == ' ':
                    i += 1
                if rest[i] == '~':
                    lists.append('~')
                    i += 1
                else:
                    d, j = 0, i
                    while True:
                        d += {'[': 1, ']': -1}.get(rest[j], 0)
                        j += 1
                        if d == 0:
                            break
                    lists.append(rest[i:j])
                    i = j
            bo, bt, dr = lists
            row = rows[-1]
            row[1][mode] = row[1].get(mode, 0) + 1
            bad = bo != '~' or (bt != '~' and mode in ('%flag', '%mean'))
            if bad:
                row[2] += 1
                row[4].append('%s %s %s ops=%s tries=%s' % (mug, kin, mode, bo, bt))
            if dr != '~':
                row[3] += 1
    E = B = R = 0
    modes = {}
    for case, md, b, rr, det in rows:
        e = sum(md.values())
        if e == 0:
            continue
        E += e; B += b; R += rr
        for k, v in md.items():
            modes[k] = modes.get(k, 0) + v
        print('%-10s E %3d  %-40s B %d  R %d' % (case, e, ' '.join('%s:%d' % kv for kv in sorted(md.items())), b, rr))
        for d in det:
            print('    BAD', d)
    print('cases %d (with an entry %d): entries %d %s, bad %d, def-read %d' % (
        len(rows), sum(1 for r in rows if r[1]), E, modes, B, R))


GATE = '--gate' in sys.argv
if __name__ == '__main__':
    if sys.argv[1] == '--cases':
        txt, ns = cases(sys.argv[3].split(','))
        open(sys.argv[2], 'w').write(txt)
        print(len(ns), 'cases:', ' '.join(ns))
    elif sys.argv[1] == '--patch':
        patch(sys.argv[2], sys.argv[3:])
    elif sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    elif sys.argv[1] == '--undef':
        from collections import Counter
        c = Counter()
        case = None
        for r in records(sys.argv[2]):
            m = re.match(r'\[%xcase %(\S+)\]', r)
            if m:
                case = m.group(1)
            elif re.match(r'\[%x(um|ur|un) ', r):
                c[(case, r)] += 1
        for (case, r), n in sorted(c.items()):
            print('%-8s %5d  %s' % (case, n, r))
        print('undefined reads executed:', sum(c.values()))
