#!/usr/bin/env python3
"""meanorphan.py (track T4, 2026-12-07, TEST ONLY): hops that pass a register no block defines.

  meanorphan.py OUTDIR [--set SET]     write OUTDIR/base.hoon (the library with the prints below),
                                       OUTDIR/lib.hoon (regport.py's tag added) and OUTDIR/test.hoon
                                       (regport.py's prelude and a driver of its own); then
  heavy.sh 4G env RUNHOON_LIB=OUTDIR/lib.hoon runhoonreg.sh OUTDIR/test.hoon 1800 > OUTDIR/out.txt
  meanorphan.py --show OUT.txt         the records in text, the blocks one per line
  meanorphan.py --count OUT.txt        the counts per case and in all

The registered corpus (regport.py's sets: regsmall, soft, mean, order are the four O49 checked).
Each case is poked by `+poke %full` (+ska-poke, +scc-of, +compiled-mono, +optimize) with the
caches emptied first (regport's --clear); after the poke, every straight of `nary.cache` and
`mono.cache` (every function the case compiled, final pass) is checked before and after
`+optimize`:
  orph   a jump argument [~ r] (a hop or a branch passing r) where NO block defines r (no
         block parameter, no op with destination r);
  und    any other read of such a register (an op's or a terminator's source).
The function's arguments, registers 0 .. n-args - 1, count as defined (the entry gets them).
Prints (raw nouns, `^-  *`):
  [%t4c case kind mug n-raw n-opt [orph und] [orph und]]  a straight with an orph or und
  [%t4raw mug blocks] [%t4opt mug blocks]                   its blocks (if at most 5,000)
  [%t4sum case kind n raw opt]                              per case and cache: straights, those
                                                            with an orph before / after +optimize
and from the library, for a compile whose nomm holds a %mean with the constant clue
[%leaf "divide-by-zero"] (`hoon.hoon`'s `+div`, by k of the %mean):
  [%t4run mug entry [orph und] blocks]  right after +run of the final pass (blocks read through
                                        cond.gen: the proxies unproxied, as +to-straight does)
  [%t4fin mug [orph und] blocks]        the straight of +finish (before +optimize)
Bells are printed as their mug, large constants as [%big mug].
"""
import os
import re
import sys

D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)

ARMS = r'''::  track T4 (TEST ONLY): orphans (hops passing a register nothing defines)
::
+$  t4-fin  $%(termin [%lti n=@ s=@uvre z=jmp o=jmp])
+$  t4-blob  [par=(list @uvre) body=(list pole) fin=t4-fin]
++  t4-want
  |=  n=nomm
  ^-  ?
  ?+  n  |
    [^ *]      |($(n -.n) $(n +.n))
    [%2 *]     |($(n p.n) $(n q.n))
    [%3 *]     $(n p.n)
    [%4 *]     $(n p.n)
    [%5 *]     |($(n p.n) $(n q.n))
    [%6 *]     |($(n p.n) $(n q.n) $(n r.n))
    [%7 *]     |($(n p.n) $(n q.n))
    [%10 *]    |($(n q.p.n) $(n q.n))
    [%11 *]    |(?@(p.n | $(n q.p.n)) $(n q.n))
    [%12 *]    |($(n p.n) $(n q.n))
    [%mean *]  |(=(k.n `[%leaf "divide-by-zero"]) $(n p.n) $(n q.n))
  ==
++  t4-dst
  |=  op=pole
  ^-  (unit @uvre)
  ?-  -.op
    %imm  `d.op
    %mov  `d.op
    %inc  `d.op
    %con  `d.op
    %hed  `d.op
    %tal  `d.op
    %cel  ~
    %lob  ~
    %equ  ~
    %hsp  ~
    %hse  ~
    %hdp  ~
    %hde  ~
    %hmp  ~
    %hme  ~
    %hcp  ~
    %hce  ~
    %spy  `d.op
    %nok  `d.op
    %cal  `d.op
    %caf  `d.op
    %cam  `d.op
    %csl  `d.op
    %csf  `d.op
    %csm  `d.op
  ==
++  t4-src
  |=  op=pole
  ^-  (list @uvre)
  ?-  -.op
    %imm  ~
    %mov  ~[s.op]
    %inc  ~[s.op]
    %con  ~[h.op t.op]
    %hed  ~[s.op]
    %tal  ~[s.op]
    %cel  ~[p.op]
    %lob  ~[p.op]
    %equ  ~[l.op r.op]
    %hsp  ~
    %hse  ~
    %hdp  ~[p.op]
    %hde  ~[p.op]
    %hmp  v.op
    %hme  v.op
    %hcp  ~
    %hce  ~
    %spy  ~[e.op p.op]
    %nok  ~[u.op f.op]
    %cal  v.op
    %caf  v.op
    %cam  v.op
    %csl  ~[s.op]
    %csf  ~[s.op]
    %csm  ~[s.op]
  ==
++  t4-fsrc
  |=  f=t4-fin
  ^-  (list @uvre)
  ?-  -.f
    %clq  ~[s.f]
    %eqq  ~[l.f r.f]
    %brn  ~[s.f]
    %brz  ~[s.f]
    %lti  ~[s.f]
    %hop  ~
    %jmp  v.f
    %jmf  v.f
    %jsp  ~[s.f]
    %jsf  ~[s.f]
    %don  ~[s.f]
    %bom  ~
  ==
++  t4-jmps
  |=  f=t4-fin
  ^-  (list jmp)
  ?-  -.f
    %clq  ~[z.f o.f]
    %eqq  ~[z.f o.f]
    %brn  ~[z.f o.f]
    %brz  ~[z.f o.f]
    %lti  ~[z.f o.f]
    %hop  ~[t.f]
    %jmp  ~
    %jmf  ~
    %jsp  ~
    %jsf  ~
    %don  ~
    %bom  ~
  ==
++  t4-orph
  |=  [n=@ud bl=(map @uwoo t4-blob)]
  ^-  [orph=(list [@ud @ud]) und=(list [@ud @ud])]
  =/  lis=(list [o=@uwoo b=t4-blob])  ~(tap by bl)
  =/  args=(list @uvre)  ?:(=(0 n) ~ (turn (gulf 0 (dec n)) |=(a=@ `@uvre`a)))
  =/  blk=(list @uvre)
    %-  zing
    %+  turn  lis
    |=  [o=@uwoo b=t4-blob]
    ^-  (list @uvre)
    (weld par.b (murn body.b t4-dst))
  =/  defs=(set @uvre)  (silt (weld args blk))
  =/  miss
    |=  [o=@uwoo rs=(list @uvre)]
    ^-  (list [@ud @ud])
    %+  murn  rs
    |=  r=@uvre
    ?:  (~(has in defs) r)  ~
    `[`@ud`o `@ud`r]
  :-  %-  zing
      %+  turn  lis
      |=  [o=@uwoo b=t4-blob]
      (miss o (zing (turn (t4-jmps fin.b) |=(j=jmp (murn args.j same)))))
  %-  zing
  %+  turn  lis
  |=  [o=@uwoo b=t4-blob]
  =/  ops=(list @uvre)  (zing (turn body.b t4-src))
  (miss o (weld ops (t4-fsrc fin.b)))
++  t4-big
  |=  n=*
  ^-  *
  ?@  n  n
  ?:  (lth (met 3 (jam n)) 400)  n
  [%big (mug n)]
++  t4-strip
  |=  bl=(map @uwoo t4-blob)
  ^-  *
  %+  turn  ~(tap by bl)
  |=  [o=@uwoo b=t4-blob]
  ^-  *
  :^  o  par.b
    %+  turn  body.b
    |=  op=pole
    ^-  *
    ?+  -.op  op
      %imm  [%imm (t4-big n.op) d.op]
      %hsp  [%hsp n.op]
      %hse  [%hse n.op]
      %hdp  [%hdp n.op p.op]
      %hde  [%hde n.op p.op]
      %hmp  [%hmp (mug a.op) v.op]
      %hme  [%hme (mug a.op) v.op]
      %hcp  [%hcp (t4-big n.op) (mug f.op)]
      %hce  [%hce (t4-big n.op) (mug f.op)]
      %cal  [%cal (mug a.op) v.op d.op]
      %caf  [%caf (mug a.op) v.op d.op]
      %cam  [%cam (mug a.op) v.op d.op]
      %csl  [%csl (mug a.op) s.op d.op]
      %csf  [%csf (mug a.op) s.op d.op]
      %csm  [%csm (mug a.op) s.op d.op]
    ==
  =/  f  fin.b
  ?+  -.f  f
    %jmp  [%jmp (mug a.f) v.f]
    %jmf  [%jmf (mug a.f) v.f]
    %jsp  [%jsp (mug a.f) s.f]
    %jsf  [%jsf (mug a.f) s.f]
  ==
'''

ANCHOR_ARM = '++  compile-scc-in\n'
ANCHOR_RUN = ('      =.  mode.gen  %run\n'
              '      =^  nex  gen  (~(run comp gen) | nomm [%done ~] ~ ~)\n')
PATCH_RUN = ('      ~?  (t4-want nomm)\n'
             '        =/  unp  |=(r=@uvre ?~(e=(~(get by cond.gen) r) r def.u.e))\n'
             '        =/  bl  (~(run by blocks.gen) (map-regs unp))\n'
             '        ^-  *\n'
             '        [%t4run (mug b) there.then.nex (t4-orph 0 bl) (t4-strip bl)]\n')
ANCHOR_FIN = ('      |=  pessimized=(unit need-ordered)\n'
              '      ^-  straight\n')
PATCH_FIN = ('      =;  t4s=straight\n'
             '        ~?  &(done (t4-want nomm))\n'
             '          ^-(* [%t4fin (mug b) (t4-orph n-args.t4s blocks.t4s) (t4-strip blocks.t4s)])\n'
             '        t4s\n')

DRIVER = r'''::  meanorphan.py (track T4): every case by +poke %full, caches emptied first, then
::  every straight it compiled checked before and after +optimize
=/  t4-scan
  |=  [nam=@tas kind=@tas m=(map bell straight)]
  ^-  [n=@ud raw=@ud opt=@ud]
  =/  lis  ~(tap by m)
  =|  acc=[n=@ud raw=@ud opt=@ud]
  |-  ^+  acc
  ?~  lis
    ~&  ^-(* [%t4sum nam kind acc])
    acc
  =/  s=straight  q.i.lis
  =/  o=straight-out  (optimize s)
  =/  r1  (t4-orph n-args.s blocks.s)
  =/  r2  (t4-orph n-args.o blocks.o)
  =/  bad=?  |(?=(^ orph.r1) ?=(^ orph.r2) ?=(^ und.r1) ?=(^ und.r2))
  ~?  bad  ^-(* [%t4c nam kind (mug p.i.lis) ~(wyt by blocks.s) ~(wyt by blocks.o) r1 r2])
  ~?  &(bad (lte ~(wyt by blocks.s) 5.000))  ^-(* [%t4raw (mug p.i.lis) (t4-strip blocks.s)])
  ~?  &(bad (lte ~(wyt by blocks.o) 5.000))  ^-(* [%t4opt (mug p.i.lis) (t4-strip blocks.o)])
  %=  $
    lis  t.lis
    acc  [+(n.acc) (add raw.acc ?:(?=(^ orph.r1) 1 0)) (add opt.acc ?:(?=(^ orph.r2) 1 0))]
  ==
=/  cases  x6tagged
|-  ^-  @
?~  cases
  ~&  [%x6fin %keys ~(wyt by code.long-ska.state)]
  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=^  p  ..poke  (poke [%full sub.i.cases fol.i.cases])
=/  a  (t4-scan nam.i.cases %nary nary.cache.state)
=/  b  (t4-scan nam.i.cases %mono mono.cache.state)
$(cases t.cases)
'''


def write(out, setname):
    import regport
    os.makedirs(out, exist_ok=True)
    lib = open(os.path.join(D, '..', '..', '..', 'desk', 'lib', 'nock-compilation.hoon')).read()
    for a in (ANCHOR_ARM, ANCHOR_RUN, ANCHOR_FIN):
        assert lib.count(a) == 1, 'anchor not found once: %r' % a[:60]
    lib = lib.replace(ANCHOR_ARM, ARMS + ANCHOR_ARM)
    lib = lib.replace(ANCHOR_RUN, ANCHOR_RUN + PATCH_RUN)
    lib = lib.replace(ANCHOR_FIN, ANCHOR_FIN + PATCH_FIN)
    base = os.path.join(out, 'base.hoon')
    open(base, 'w').write(lib)
    names = regport.names_of(setname)
    open(os.path.join(out, 'test.hoon'), 'w').write(regport.prelude(names) + DRIVER)
    regport.write_lib(out, base)


# --- reading the prints -------------------------------------------------------------------

def parse(t):
    """a printed raw noun: atoms with dots, cells [a b c] (right-nested), ~ is 0"""
    toks = re.findall(r'\[|\]|[^\s\[\]]+', t)
    pos = 0

    def one():
        nonlocal pos
        k = toks[pos]; pos += 1
        if k == '[':
            xs = []
            while toks[pos] != ']':
                xs.append(one())
            pos += 1
            v = xs[-1]
            for x in reversed(xs[:-1]):
                v = (x, v)
            return v
        if k == '~':
            return 0
        k = k.replace('.', '')
        if k.startswith('0x'):
            return int(k[2:], 16)
        return int(k)
    return one()


def lst(n):
    out = []
    while isinstance(n, tuple):
        out.append(n[0]); n = n[1]
    return out


def cord(n):
    if not isinstance(n, int) or n == 0:
        return None
    b = n.to_bytes((n.bit_length() + 7) // 8, 'little')
    try:
        s = b.decode('ascii')
    except UnicodeDecodeError:
        return None
    return s if re.fullmatch(r'[a-z0-9\-]+', s) else None


def text(n):
    """a noun as text, atoms that read as tags shown as %tag"""
    if isinstance(n, tuple):
        xs = lst(n)
        if isinstance(n, tuple) and all(isinstance(x, int) for x in xs) and len(xs) > 3 \
                and all(32 <= x < 127 for x in xs):
            return '"' + ''.join(chr(x) for x in xs) + '"'
        tail = n
        parts = []
        while isinstance(tail, tuple):
            parts.append(text(tail[0])); tail = tail[1]
        if tail != 0:
            parts.append('. ' + text(tail))
        return '[' + ' '.join(parts) + ']'
    c = cord(n)
    if c is not None and len(c) >= 2 and not c.isdigit():
        return '%' + c
    return str(n)


def reg(x):
    return 'r%d' % x


def jmp(j):
    args, there = j
    return '%d %s' % (there, '[' + ' '.join('none' if a == 0 else reg(a[1]) for a in lst(args)) + ']')


def op_text(op):
    tag = cord(op[0])
    rest = op[1]
    if tag in ('mov', 'inc', 'hed', 'tal'):
        return '%s %s -> %s' % (tag, reg(rest[0]), reg(rest[1]))
    if tag == 'con':
        return 'con %s %s -> %s' % (reg(rest[0]), reg(rest[1][0]), reg(rest[1][1]))
    if tag == 'imm':
        return 'imm %s -> %s' % (text(rest[0]), reg(rest[1]))
    if tag in ('cel', 'lob'):
        return '%s %s' % (tag, reg(rest))
    if tag in ('cal', 'caf', 'cam'):
        return '%s 0x%x %s -> %s' % (tag, rest[0], [reg(x) for x in lst(rest[1][0])], reg(rest[1][1]))
    if tag in ('csl', 'csf', 'csm'):
        return '%s 0x%x %s -> %s' % (tag, rest[0], reg(rest[1][0]), reg(rest[1][1]))
    if tag in ('hcp', 'hce'):
        return '%s %s f=0x%x' % (tag, text(rest[0]), rest[1])
    if tag in ('hdp', 'hde'):
        return '%s %s %s' % (tag, text(rest[0]), reg(rest[1]))
    if tag in ('hmp', 'hme'):
        return '%s 0x%x %s' % (tag, rest[0], [reg(x) for x in lst(rest[1])])
    return text(op)


def fin_text(f):
    tag = cord(f[0]); r = f[1]
    if tag in ('brn', 'brz', 'clq'):
        return '%s %s ? %s : %s' % (tag, reg(r[0]), jmp(r[1][0]), jmp(r[1][1]))
    if tag == 'eqq':
        return 'eqq %s %s ? %s : %s' % (reg(r[0]), reg(r[1][0]), jmp(r[1][1][0]), jmp(r[1][1][1]))
    if tag == 'lti':
        return 'lti %d %s ? %s : %s' % (r[0], reg(r[1][0]), jmp(r[1][1][0]), jmp(r[1][1][1]))
    if tag == 'hop':
        return 'hop ' + jmp(r)
    if tag == 'don':
        return 'don ' + reg(r)
    if tag == 'bom':
        return 'bom' + ('' if r == 0 else ' (would go to %d)' % r[1])
    if tag in ('jmp', 'jmf'):
        return '%s 0x%x %s' % (tag, r[0], [reg(x) for x in lst(r[1] if tag == 'jmp' else r[1][0])])
    if tag in ('jsp', 'jsf'):
        return '%s 0x%x %s' % (tag, r[0], reg(r[1] if tag == 'jsp' else r[1][0]))
    return text(f)


def blocks_text(bl):
    out = []
    for b in sorted(lst(bl), key=lambda b: b[0]):
        o, (par, (body, fin)) = b
        ops = '; '.join(op_text(x) for x in lst(body))
        out.append('  %3d: (%s) %s%s' % (o, ' '.join(reg(x) for x in lst(par)), (ops + '; ') if ops else '',
                                         fin_text(fin)))
    return '\n'.join(out)


def pairs(n):
    return ['%d:r%d' % (a, b) for a, b in lst(n)]


def records(path):
    import regport
    return [r for r in regport.records(path) if r.startswith('[') and not r.startswith('[%')]


# --- feasibility of the orphans (--feas) ---------------------------------------------------

def cfg(bl):
    """label -> (params, ops, fin) as python values"""
    g = {}
    for b in lst(bl):
        o, (par, (body, fin)) = b
        g[o] = (lst(par), [(cord(x[0]), x[1]) for x in lst(body)], (cord(fin[0]), fin[1]))
    return g


def jumps(fin):
    tag, r = fin
    if tag in ('brn', 'brz', 'clq'):
        return [r[1][0], r[1][1]]
    if tag == 'eqq':
        return [r[1][1][0], r[1][1][1]]
    if tag == 'lti':
        return [r[1][1][0], r[1][1][1]]
    if tag == 'hop':
        return [r]
    return []


def static_reach(g):
    seen, todo = set(), [0]
    while todo:
        o = todo.pop()
        if o in seen or o not in g:
            continue
        seen.add(o)
        for j in jumps(g[o][2]):
            todo.append(j[1])
    return seen


def canon(g):
    """a register's value as a static name: through `mov`, and through a block parameter whose
    every incoming argument has the same name (SSA: one definition, so one value per run)"""
    src = {}
    for o, (par, ops, fin) in g.items():
        for tag, x in ops:
            if tag == 'mov':
                src[x[1]] = ('mov', x[0])
    inc = {}
    for o, (par, ops, fin) in g.items():
        for args, there in jumps(fin):
            if there in g:
                for p, a in zip(g[there][0], lst(args)):
                    inc.setdefault(p, []).append(None if a == 0 else a[1])
    memo = {}

    def c(r, depth=0):
        if r in memo:
            return memo[r]
        memo[r] = r
        v = r
        if depth < 200:
            if r in src:
                v = c(src[r][1], depth + 1)
            elif r in inc and None not in inc[r]:
                cs = {c(a, depth + 1) for a in inc[r]}
                if len(cs) == 1:
                    v = cs.pop()
        memo[r] = v
        return v
    return c


def feasible(g, target, cap=300000):
    """is there a path from block 0 to `target` on which the tests of brn / brz agree?  A test
    is of a register's value: its static name (+canon), and for a tested block parameter whose
    incoming arguments differ, the argument of the jump the path took (SSA, acyclic: bound once
    per path; `none` is a value of its own that no test decides).  State: (block, facts, the
    bindings of those parameters)"""
    c = canon(g)
    tested = set()
    for o, (par, ops, fin) in g.items():
        if fin[0] in ('brn', 'brz'):
            tested.add(c(fin[1][0]))
    amb = {p for o, (par, ops, fin) in g.items() for p in par if c(p) == p and p in tested}
    seen = set()
    todo = [(0, frozenset(), frozenset())]
    while todo:
        st = todo.pop()
        if st in seen:
            continue
        seen.add(st)
        if len(seen) > cap:
            return None
        o, facts, env = st
        if o == target:
            return True
        if o not in g:
            continue
        envd = dict(env)

        def val(r):
            k = c(r)
            return envd.get(k, k)

        def go(j, extra):
            args, there = j
            e2 = envd
            if there in g:
                ps = g[there][0]
                upd = {}
                for p, a in zip(ps, lst(args)):
                    if p in amb:
                        upd[p] = ('none', there, p) if a == 0 else val(a[1])
                if upd:
                    e2 = {**envd, **upd}
            fz = dict(facts)
            for k, fact in extra:
                old = fz.get(k)
                if old is None:
                    fz[k] = fact
                elif old == fact:
                    pass
                elif fact == 'nz' and old == 1:
                    pass
                elif fact == 1 and old == 'nz':
                    fz[k] = 1
                else:
                    return
            todo.append((there, frozenset(fz.items()), frozenset(e2.items())))
        tag, r = g[o][2]
        if tag in ('brn', 'brz'):
            v = val(r[0])
            if isinstance(v, tuple) and v[0] == 'none':
                # a test of an undefined register: either way (conservative)
                go(r[1][0], []); go(r[1][1], [])
            else:
                go(r[1][0], [(v, 0)])
                go(r[1][1], [(v, 1 if tag == 'brn' else 'nz')])
            continue
        for jj in jumps(g[o][2]):
            go(jj, [])
    return False


def feas_main(path):
    recs = [parse(r) for r in records(path)]
    case = None
    want = {}
    tally = {'A': 0, 'B': 0, 'C': 0, '?': 0}
    rows = []
    for r in recs:
        tag = cord(r[0])
        if tag == 'case':
            case = cord(r[1]); continue
        if tag == 't4c':
            nam, (kind, (m, (nr, (no, (r1, r2))))) = r[1]
            want[(cord(nam), cord(kind), m)] = (lst(r1[0]), lst(r2[0]))
            last = (cord(nam), cord(kind), m)
        elif tag in ('t4raw', 't4opt'):
            m, bl = r[1]
            key = last
            assert key[2] == m
            orph = want[key][0 if tag == 't4raw' else 1]
            if not orph:
                continue
            g = cfg(bl)
            reach = static_reach(g)
            for o, reg in orph:
                if o not in reach:
                    c = 'A'
                else:
                    f = feasible(g, o)
                    c = '?' if f is None else ('C' if f else 'B')
                tally[c] += 1
                rows.append('%s %s %s 0x%x blocks %d: hop in %d passes r%d: %s' % (
                    tag[2:], key[0], key[1], m, len(g), o, reg,
                    {'A': 'A unreachable', 'B': 'B reachable, infeasible', 'C': 'C FEASIBLE', '?': '? cap'}[c]))
    print('\n'.join(rows))
    print('orphan hops: A (no static path) %d, B (static path, the tests disagree) %d, C (feasible) %d, ? %d'
          % (tally['A'], tally['B'], tally['C'], tally['?']))


def main(a):
    if a[0] == '--feas':
        feas_main(a[1]); return
    if a[0] in ('--show', '--count'):
        recs = [parse(r) for r in records(a[1])]
        case = None
        tot = {}
        for r in recs:
            tag = cord(r[0])
            if tag == 'case':
                case = cord(r[1]); continue
            if a[0] == '--count':
                if tag == 't4sum':
                    nam, (kind, (n, (raw, opt))) = r[1]
                    print('%-6s %-5s straights %4d  orphan raw %3d  opt %3d' % (cord(nam), cord(kind), n, raw, opt))
                    t = tot.setdefault(cord(kind), [0, 0, 0])
                    t[0] += n; t[1] += raw; t[2] += opt
                continue
            if tag == 't4c':
                nam, (kind, (m, (nr, (no, (r1, r2))))) = r[1]
                print('[%s %s] 0x%x blocks %d -> %d  raw orph %s und %s  opt orph %s und %s' % (
                    cord(nam), cord(kind), m, nr, no, pairs(r1[0]), pairs(r1[1]), pairs(r2[0]), pairs(r2[1])))
            elif tag in ('t4raw', 't4opt'):
                print('%s 0x%x\n%s' % (tag, r[1][0], blocks_text(r[1][1])))
            elif tag == 't4run':
                m, (there, (o, bl)) = r[1]
                print('t4run 0x%x entry %d  orph %s und %s\n%s' % (m, there, pairs(o[0]), pairs(o[1]), blocks_text(bl)))
            elif tag == 't4fin':
                m, (o, bl) = r[1]
                print('t4fin 0x%x  orph %s und %s\n%s' % (m, pairs(o[0]), pairs(o[1]), blocks_text(bl)))
        if a[0] == '--count':
            for k, t in tot.items():
                print('total %-5s straights %5d  orphan raw %3d  opt %3d' % (k, t[0], t[1], t[2]))
        return
    out = a[0]
    setname = a[a.index('--set') + 1] if '--set' in a else 'mean'
    write(out, setname)


if __name__ == '__main__':
    main(sys.argv[1:])
