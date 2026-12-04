#!/usr/bin/env python3
# usage: sccloop.py OUTDIR      then
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 900 > out.txt
#   tools/hoon/sccloop.py --lean out.txt > lemmas/Ska/SccLoopData.lean
# The sweep loop of +compile-scc-in (README Gaps 21, lemmas/Ska/SccLoop.lean) on the real
# compiler.  The instrumented copy of the library prints, as raw nouns (bells as their mugs):
#   [%scc S done mem kids]     at the start of the arm (kids: each member with its kids' mugs)
#   [%ord S order]             the DFS postorder
#   [%top S top]               the needs of the %may sweep
#   [%rd S b mode keep views]  at the start of member: each kid's need (map-local, else top,
#                              else none) and its entry of sure.cache (else none)
#   [%out S b mode keep need-new sur-raw sur was moved cape prev need-pessimized]
#   [%swp S counter any tick]  after each sweep of the loop
#   [%fin S entries]           the needs of the entries the final pass returns
#   [%col S mem kids hot]      (track I18) the members with a `call.cole` entry, the kids (callees
#                              in the SCC, one per calling member) with one, the kids with a hot driver
# Track I15 (2026-12-04, Hoon 2b315ccb: `keep` of a sweep is `!free`, the kept `sur` is +meet-sure):
#   sccloop.py OUTDIR --meet   the same library and a driver for the cases of MEET (SCCs on the
#                              sample [[a b] [c d]] in which a %must compile runs with keep set and
#                              an entry of sure.cache, so +meet-sure runs: found by search, see
#                              README), followed by the ARM +meet-sure itself on every pair of the
#                              shapes of SHAPES:  [%ms a b (meet-sure a b)]
# Track I18 (2026-12-04, LEDGER 10.3 F6):
#   sccloop.py OUTDIR --ring   the same library and a driver for the cases of RING: SCCs whose
#                              members are registered (`~/` gates), so every sweep compile has a
#                              direct call to a bell with a ring (dump: sccloopring.txt)
#   tools/hoon/sccloop.py --lean tools/hoon/sccloopdump.txt tools/hoon/sccloopmeet.txt tools/hoon/sccloopring.txt
#                              > lemmas/Ska/SccLoopData.lean      (MANIFEST row `loopdata`; the
#                              committed dumps are the first of the two evaluations of runhoon.sh)
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(os.path.join(D, '..', '..', '..'))


def cord(n):
    s = b''
    while n:
        s += bytes([n & 255]); n >>= 8
    return s.decode('latin1')


def parse(t):
    """A raw noun as printed by ~& of a `*`: atoms in @ud with dots, cells in brackets."""
    toks = re.findall(r'\[|\]|[0-9.]+|~', t)
    pos = [0]

    def one():
        x = toks[pos[0]]; pos[0] += 1
        if x == '[':
            xs = []
            while toks[pos[0]] != ']':
                xs.append(one())
            pos[0] += 1
            r = xs[-1]
            for y in reversed(xs[:-1]):
                r = (y, r)
            return r
        if x == '~':
            return 0
        return int(x.replace('.', ''))
    return one()


def lst(n):
    out = []
    while n != 0:
        out.append(n[0]); n = n[1]
    return out


def need(n):
    """need-ordered as Lean."""
    h, t = n
    if isinstance(h, tuple):
        return '(.pair %s %s)' % (need(h), need(t))
    c = cord(h)
    if c == 'none': return '.none'
    if c == 'this': return '.this'
    if c == 'both': return '(.both %s %s)' % (need(t[0]), need(t[1]))
    raise Exception(c)


def cape(n):
    if isinstance(n, tuple):
        return '(.cell %s %s)' % (cape(n[0]), cape(n[1]))
    return '.yes' if n == 0 else '.no'


def loy(n): return 'true' if n == 0 else 'false'


def records(path):
    """The prints of a run, one noun each; of the two evaluations of runhoon.sh the first."""
    raw = open(path).read().split('\n')
    ls = []; cur = None; dep = 0
    for l in raw:
        if cur is None:
            if not l.startswith('['):
                continue
            cur = ''
        cur += ' ' + l.strip()
        dep += l.count('[') - l.count(']')
        if dep == 0:
            ls.append(cur.strip()); cur = None
    h = len(ls) // 2
    if ls[:h] == ls[h:]:
        ls = ls[:h]
    return ls


if sys.argv[1] == '--dump':
    # the records of a run, the first evaluation, one per line (what --lean reads back)
    print('\n'.join(records(sys.argv[2])))
    sys.exit(0)

if sys.argv[1] == '--lean':
    evs = [parse(l) for f in sys.argv[2:] for l in records(f)]
    meets = [e[1] for e in evs if cord(e[0]) == 'ms']
    evs = [e for e in evs if cord(e[0]) != 'ms']
    # group per case and scc
    case = None; groups = {}; keys = []
    for e in evs:
        tag = cord(e[0])
        if tag == 'case':
            case = cord(e[1]); continue
        s = e[1][0]
        k = (case, s)
        if k not in groups:
            groups[k] = []; keys.append(k)
        groups[k].append((tag, e[1][1]))
    print('import lemmas.Ska.SccLoop\n')
    print('/-! Generated by `tools/hoon/sccloop.py --lean` from the dump of `tools/hoon/sccloop.py`')
    print('    (the instrumented `+compile-scc-in`).  Bells are their mugs. -/\n')
    print('namespace Formalization.SkaModel.SccLoop\nopen Formalization.SkaModel\n')
    n = 0
    names = []
    rings = []
    for (cs, s) in keys:
        g = groups[(cs, s)]
        scc = [x for t, x in g if t == 'scc']
        if not scc: continue
        done, rest = scc[0]
        if done == 0: continue          # a lone bell that does not call itself
        mem = lst(rest[0]); kids = [(b, lst(ks)) for b, ks in lst(rest[1])]
        order = lst([x for t, x in g if t == 'ord'][0])
        top = [(b, need(v)) for b, v in lst([x for t, x in g if t == 'top'][0])]
        rds = [x for t, x in g if t == 'rd']
        outs = [x for t, x in g if t == 'out']
        swps = [x for t, x in g if t == 'swp']
        fin = [(b, need(v)) for b, v in lst([x for t, x in g if t == 'fin'][0])]
        assert len(rds) == len(outs)
        comp = []
        capes = {}
        for r, o in zip(rds, outs):
            b, (mode, (keep, views)) = r
            b2, (mode2, (keep2, rest2)) = o
            assert (b, mode, keep) == (b2, mode2, keep2)
            nn, (surr, (sur, (was, (moved, (cp, (prev, np)))))) = rest2
            capes[b] = cape(cp)
            vs = ', '.join('(%d, %s, %s)' % (k, need(kn), need(ks)) for k, (kn, ks) in
                           [(v[0], v[1]) for v in lst(views)])
            comp.append('{ b := %d, mode := .%s, keep := %s, views := [%s], nn := %s, surRaw := %s, sur := %s, was := %s, moved := %s, prev := %s, np := %s }'
                        % (b, cord(mode), loy(keep), vs, need(nn), need(surr), need(sur),
                           'none' if was == 0 else 'some ' + need(was[1]), loy(moved),
                           'none' if prev == 0 else 'some ' + need(prev[1]), need(np)))
        col = [x for t, x in g if t == 'col']
        if col and lst(col[0][1][0]):
            # track I18: a member has a kid with a `call.cole` entry (a sweep at a registered callee)
            rings.append('(%d, %s, %s, %s)' % (n, lst(col[0][0]), lst(col[0][1][0]), lst(col[0][1][1])))
        nm = 'd%d' % n; n += 1; names.append(nm)
        print('/-- case `%%%s`, SCC of %d bells, %d sweeps. -/' % (cs, len(mem), len(swps)))
        print('def %s : Dump where' % nm)
        print('  mem := %s' % mem)
        print('  order := %s' % order)
        print('  kids := [%s]' % ', '.join('(%d, %s)' % (b, ks) for b, ks in kids))
        print('  capes := [%s]' % ', '.join('(%d, %s)' % (b, capes.get(b, '.no')) for b in mem))
        print('  top := [%s]' % ', '.join('(%d, %s)' % x for x in top))
        print('  comps := [\n    %s]' % ',\n    '.join(comp))
        print('  sweeps := [%s]' % ', '.join(loy(x[1][0]) for x in swps))
        print('  fin := [%s]\n' % ', '.join('(%d, %s)' % x for x in fin))
    print('def dumps : List Dump := [%s]\n' % ', '.join(names))
    print('/-- The SCCs in which a member calls a bell with a `call.cole` entry (track I18): the index in')
    print('`dumps`, the members with an entry, the kids with an entry, the kids with a hot driver. -/')
    print('def rings : List (Nat × List Nat × List Nat × List Nat) := [\n  %s]\n' % ',\n  '.join(rings))
    print('/-- The arm `+meet-sure` on pairs of shapes: `(a, b, (meet-sure a b))`. -/')
    print('def meets : List (NeedOrd × NeedOrd × NeedOrd) := [\n  %s]\n'
          % ',\n  '.join('(%s, %s, %s)' % (need(a), need(b), need(c)) for a, (b, c) in meets))
    print('end Formalization.SkaModel.SccLoop')
    sys.exit(0)

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
src = open(os.path.join(W, 'desk/lib/nock-compilation.hoon')).read().split('\n')
a = src.index('++  compile-scc-in')
z = src.index('++  bake-need')


def ins(anchor, lines, after=True):
    z = src.index('++  bake-need')
    k = [i for i in range(a, z) if src[i] == anchor]
    assert len(k) == 1, anchor
    i = k[0] + 1 if after else k[0]
    src[i:i] = lines


ins('  =/  done=?  &(?=([* ~ ~] scc) !(~(has ju kids) n.scc n.scc))', [
    '  ~&  ^-  *',
    '      :*  %scc  (mug scc)  done  (turn ~(tap in scc) mug)',
    '          %+  turn  ~(tap in scc)',
    '          |=(b=bell [(mug b) (turn ~(tap in (~(get ju kids) b)) mug)])',
    '      ==',
])
# track I18: the members and their kids that have a `call.cole` entry, the kids with a hot driver
ins('  =/  done=?  &(?=([* ~ ~] scc) !(~(has ju kids) n.scc n.scc))', [
    '  ~&  ^-  *',
    '      =/  ks=(list bell)',
    '        %-  zing  %+  turn  ~(tap in scc)',
    '        |=(b=bell ~(tap in (~(get ju kids) b)))',
    '      =/  cole  call.cole.jets.long-ska',
    '      :*  %col  (mug scc)',
    '          (turn (skim ~(tap in scc) |=(b=bell (~(has by cole) b))) mug)',
    '          (turn (skim ks |=(b=bell (~(has by cole) b))) mug)',
    '          (turn (skim ks |=(b=bell ?=(^ (biff (~(get by cole) b) ~(get by jets-hot))))) mug)',
    '      ==',
])
ins('    =/  comp  (comp scc long-ska jets-hot map-local top b)', [
    '    ~&  ^-  *',
    '        :*  %rd  (mug scc)  (mug b)  mode  keep',
    '            %+  turn  ~(tap in (~(get ju kids) b))',
    '            |=  k=bell',
    '            :+  (mug k)',
    '              ?^  s=(~(get by map-local) k)  need.u.s',
    '              (~(gut by top) k [%none ~])',
    '            (~(gut by sure.cache) k [%none ~])',
    '        ==',
])
ins('    ?~  s-previous=(~(get by map-local) b)', [
    '    ~&  ^-  *',
    '        =/  sp  (~(get by map-local) b)',
    '        :*  %out  (mug scc)  (mug b)  mode  keep  need-new  ^sur  sur  was  moved',
    '            cape.less.b',
    '            ?~(sp ~ `need.u.sp)',
    '            ?~(sp need-new (msg-need-ord need-new need.u.sp cape.less.b))',
    '        ==',
], after=False)
ins('      [m c(nary (~(uni by nary.c) m))]', [
    '      ~&  ^-  *',
    '          [%fin (mug scc) (turn ~(tap by m) |=([b=bell s=straight] [(mug b) need.s]))]',
], after=False)
ins('  ::  A callee in the SCC that has no shape yet is not taken to read', [
    '  ~&  ^-(* [%ord (mug scc) (turn order mug)])',
], after=False)
ins('  =/  top=(map bell need-ordered)  (~(run by may) |=(s=straight need.s))', [
    '  ~&  ^-  *',
    '      [%top (mug scc) (turn ~(tap by top) |=([b=bell n=need-ordered] [(mug b) n]))]',
])
ins('  ?.  any.st.res  (final & map-local cache)', [
    '  ~&  ^-(* [%swp (mug scc) counter any.st.res tick.st.res])',
], after=False)
open(os.path.join(out, 'lib.hoon'), 'w').write('\n'.join(src))

# The driver: each case is a gate (built here, context included) slammed on the subject.
CASES = r'''
=/  cases=(list [nam=@tas gat=*])
  :~  :-  %dec   =>  ~  |=(a=@ =|(b=@ |-(?:(.=(a .+(b)) b $(b .+(b))))))
      :-  %lent  =>  ~  |=(l=* =|(n=@ |-(?@(l n $(l +.l, n .+(n))))))
      :-  %lfl   =>  ~  |=(t=* |-(?@(t t $(t -.t))))
      :-  %flat  =>  ~  |=(t=* =|(a=* |-(?@(t [t a] $(t -.t, a $(t +.t))))))
      :-  %evod
        =>  ~  =<  ev
        |%  ++  ev  |=(n=@ ?:(.=(0 n) & (od (dc n))))
            ++  od  |=(n=@ ?:(.=(0 n) | (ev (dc n))))
            ++  dc  |=(a=@ =|(b=@ |-(?:(.=(a .+(b)) b $(b .+(b))))))
        --
      :-  %cyc3
        =>  ~  =<  a
        |%  ++  a  |=(n=@ ?:(.=(0 n) 0 (b (dc n))))
            ++  b  |=(n=@ ?:(.=(0 n) 1 (c (dc n))))
            ++  c  |=(n=@ ?:(.=(0 n) 2 (a (dc n))))
            ++  dc  |=(a=@ =|(b=@ |-(?:(.=(a .+(b)) b $(b .+(b))))))
        --
      :-  %pq
        =>  ~  =<  p
        |%  ++  p  |=(x=* ?@(x 0 (q +.x)))
            ++  q  |=(x=* ?@(x 1 (p -.x)))
        --
      :-  %pq2
        =>  ~  =<  p
        |%  ++  p  |=(x=* ?@(x 0 ?@(-.x 1 (q +.x))))
            ++  q  |=(x=* ?@(x 1 (r -.x)))
            ++  r  |=(x=* ?@(x 2 ?@(+.x (p x) (p +.x))))
        --
      :-  %swap  =>  ~  |=([a=@ b=@ c=@] |-(?:(.=(a 0) b $(a +(a), b c, c b))))
      :-  %fld   =>  ~  |=(s=[i=@ j=@ k=*] |-(?:(.=(i.s 0) k.s $(i.s .+(i.s), k.s [j.s k.s]))))
      :-  %self2
        =>  ~  =<  a
        |%  ++  a  |=(x=* ?@(x 0 ?@(-.x (a +.x) (b -.x))))
            ++  b  |=(x=* ?@(x 1 (a [+.x -.x])))
        --
      :-  %deep
        =>  ~  =<  a
        |%  ++  a  |=(x=[p=* q=*] ?@(p.x q.x (b [-.p.x q.x])))
            ++  b  |=(y=[p=* q=*] ?@(q.y (a [+.y p.y]) (c [q.y p.y])))
            ++  c  |=(z=[p=* q=*] ?@(p.z (a z) (a [+.p.z q.z])))
        --
      :-  %ack
        =>  ~  =<  ack
        |%  ++  ack
              |=  [m=@ n=@]
              ?:  .=(0 m)  .+(n)
              ?:  .=(0 n)  (ack (dc m) 1)
              (ack (dc m) (ack m (dc n)))
            ++  dc  |=(a=@ =|(b=@ |-(?:(.=(a .+(b)) b $(b .+(b))))))
        --
      :-  %tree
        =>  ~  =<  sz
        |%  ++  sz  |=(t=* ?@(t 0 (ad (sz -.t) (sz +.t))))
            ++  ad  |=([a=@ b=@] |-(?:(.=(0 a) b $(a (dc a), b .+(b)))))
            ++  dc  |=(a=@ =|(b=@ |-(?:(.=(a .+(b)) b $(b .+(b))))))
        --
      :-  %grow
        =>  ~  =<  a
        |%  ++  a  |=(x=* ?@(x 0 (b x)))
            ++  b  |=(x=* ?@(x 1 ?@(+.x (a -.x) (c x))))
            ++  c  |=(x=* ?@(x 2 ?@(-.x (a +.x) (b [-.-.x +.x]))))
        --
      :-  %deep4
        =>  ~  =<  a
        |%  ++  a  |=(x=[p=* q=*] ?@(p.x q.x (b [-.p.x q.x])))
            ++  b  |=(y=[p=* q=*] ?@(q.y (c [+.y p.y]) (c [q.y p.y])))
            ++  c  |=(z=[p=* q=*] ?@(p.z (d z) (d [+.p.z q.z])))
            ++  d  |=(w=[p=* q=*] ?@(q.w (a w) (a [q.w p.w])))
        --
      :-  %deep2
        =>  ~  =<  a
        |%  ++  a  |=(x=[p=* q=*] ?@(p.x q.x ?@(q.x (b x) (c [-.p.x q.x]))))
            ++  b  |=(y=[p=* q=*] (a [q.y p.y]))
            ++  c  |=(z=[p=* q=*] ?@(q.z (a [+.z p.z]) (b [-.q.z p.z])))
        --
      :-  %rot3
        =>  ~  =<  a
        |%  ++  a  |=(s=[i=* j=* k=*] ?@(i.s j.s (b [j.s k.s -.i.s])))
            ++  b  |=(s=[i=* j=* k=*] ?@(j.s k.s (c [k.s +.j.s i.s])))
            ++  c  |=(s=[i=* j=* k=*] ?@(k.s i.s (a [i.s j.s -.k.s])))
        --
  ==
'''

# Track I15: SCCs in which a %must compile runs with `keep` set and an entry of sure.cache (the
# member is dirty and no need of the SCC changed at or after its last compile), so +meet-sure runs.
# `g26` is case g26 of sccstress.py seed 2; `m1`, `m4`, `m7` were written by hand (a self call on
# the parts rotated, the head of a part read); the rest were found by generated search (README).
# Track X2 (2026-12-04): in the 14 above the two arguments of +meet-sure are equal at every kept
# compile.  `x2u`, `x2v`, `x2w`, `x2d` were CONSTRUCTED so that they differ: three members X1, X2, X3
# in sweep order, X1's first call is to X2, X2's first call is to X3, X2 also calls X1.  X2 takes of
# X3 what the sweep before left (X3 comes after it), X1 takes of X2 what the sweep before left.  In
# `x2u` (X1 `p`, X2 `r`, X3 `q`) X3's entry of sure.cache covers its %may need not (the fork) and its
# %must need does, so X2's call to X3 is soft in the first sweep and not in the second, X2's entry
# grows there, and X1 finds that one sweep later, at a kept compile: it finds its sample's shape and
# its entry is `none` (the meet is `none`, not what the compile found).  `x2v`: X2's call to X1 is a
# tail call.  `x2w`: X1 reads a part first, so its entry is not `none` (the meet is the entry).
# `x2d` (four members; X1 `p`, X2 `r`, X3 `q`): X3's need gains a cell in the first sweep that its
# %may need lacks, X2's call to X3 turns soft in the second sweep, and X1's kept compile finds `none`
# under an entry that is a shape (the meet is what the compile found, and the entry moves).  Every
# member's own reads fix its need, so no need changes after the first sweep.
MEET = '''
g26
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] (p [[+.s s] [0 c.s]]))

m1
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] (p [[b.s c.s] [d.s -.a.s]]))

m4
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] (p [[b.s -.a.s] [d.s -.c.s]]))

m7
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] (p [[c.s -.a.s] [-.b.s d.s]]))

k1-0
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.-.a.s ?:(.=(c.s 0) (q [[b.s c.s] [a.s d.s]]) (q s))))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s =+(y=(q [[d.s a.s] [c.s b.s]]) [y ?:(.=(a.s 0) (r s) (r s))])))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.d.s =+(y=(r s) [y (q [[b.s d.s] [a.s c.s]])])))

k1-10
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s =+(y=(t [[c.s +.b.s] [d.s a.s]]) [y (r s)])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.d.s (p s)))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s (r [[b.s a.s] [c.s d.s]])))
  ++  t  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.b.s (t [[+.b.s c.s] [b.s d.s]])))

k1-16
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.-.a.s =+(y=(r s) [y ?:(.=(d.s 0) (q [[c.s -.a.s] [d.s b.s]]) (r s))])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=[-.a.s -.b.s] (q [[d.s c.s] [a.s b.s]])))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=[-.a.s -.b.s] (q [[d.s c.s] [a.s b.s]])))

k2-0
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s (p [[d.s a.s] [b.s c.s]])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.-.a.s (p [[a.s b.s] [-.s d.s]])))

k2-16
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s (p [[b.s a.s] [+.b.s c.s]])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.d.s (p s)))

k2-21
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=[-.a.s -.b.s] =+(y=(r s) [y (q [[c.s a.s] [d.s b.s]])])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.-.a.s (q [[b.s d.s] [c.s a.s]])))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=[-.a.s -.b.s] =+(y=(t [[d.s c.s] [b.s a.s]]) [y (r [[d.s b.s] [c.s a.s]])])))
  ++  t  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s =+(y=(r s) [y ?:(.=(d.s 0) (q s) (p s))])))

h1-8
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.d.s =+(y=(q [[c.s +.s] [d.s 0]]) [d.s x y])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=+.a.s =+(y=(q [[0 +.b.s] [a.s b.s]]) [x y])))

h1-11
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.c.s =+(y=(p [[-.a.s +.d.s] [+.b.s d.s]]) [-.b.s a.s -.d.s x y])))

h2-1
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=a.s (p [[+.d.s -.s] [-.c.s 0]])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.-.a.s ?:(.=(b.s 0) =+(y=(p [[-.c.s b.s] [a.s +.d.s]]) [x y]) (q [[+.d.s +.d.s] [+.d.s -.s]]))))

h2-4
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s (p [[b.s -.a.s] [d.s d.s]])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=a.s =+(y=(p [[s b.s] [b.s +.d.s]]) [-.d.s d.s x y])))

x2u
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(r s) [y -.a.s a.s -.b.s b.s c.s d.s]))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s ?:(.=(d.s 0) c.s (r s))))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.b.s =+(y=(q s) =+(z=(p s) [y z -.a.s a.s b.s c.s d.s]))))

x2v
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.b.s =+(y=(r s) =+(w=[-.a.s a.s b.s c.s d.s] (q s)))))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(p s) [y -.a.s a.s -.b.s b.s c.s d.s]))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s ?:(.=(d.s 0) c.s (p s))))

x2w
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s =+(y=(q s) [y -.a.s a.s -.b.s b.s c.s d.s])))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.b.s =+(y=(r s) =+(z=(p s) [y z -.a.s a.s b.s c.s d.s]))))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s ?:(.=(d.s 0) c.s (q s))))

x2d
  ++  p  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(r s) [y a.s b.s c.s d.s]))
  ++  q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s ?:(.=(d.s 0) (t s) (r [[b.s a.s] [c.s d.s]]))))
  ++  r  |=(s=[[a=* b=*] [c=* d=*]] =+(y=(q s) =+(z=(p s) [y z a.s b.s c.s d.s])))
  ++  t  |=(s=[[a=* b=*] [c=* d=*]] ?:(.=(c.s 0) -.b.s (q [[b.s a.s] [c.s d.s]])))
'''


def shapes():
    """The shapes the arm +meet-sure is run on, as Hoon: `none`, `this`, and the pairs and
    `%both`s of shapes, two levels deep at 12 picked halves."""
    b = ['[%none ~]', '[%this ~]']
    l1 = b + ['[%s %s]' % (h, t) for h in b for t in b] + ['[%%both %s %s]' % (h, t) for h in b for t in b]
    pick = [l1[i] for i in (0, 1, 3, 4, 7, 9)]
    l2 = ['[%s %s]' % (h, t) for h in pick for t in pick if (h, t) != (pick[0], pick[0])][::3]
    l2 += ['[%%both %s %s]' % (h, t) for h in pick for t in pick][1::3]
    return l1 + l2


# Track I18 (2026-12-04, LEDGER 10.3 F6): SCCs whose members are REGISTERED (`~/` gates of a `~%`
# core).  The poked formula builds the core, so +ska-poke registers it and `call.cole` holds the
# members' bells: every direct call of a sweep compile below is a call to a bell with a ring (and no
# hot driver: `jets-hot` is `~`).  `ring1`, `ring2` are the inputs of `sweepleaf.py --small`.
RING = r'''
=/  cases=(list [nam=@tas fol=*])
  :~  :-  %ring1
      =>  *
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %ra  ~  ~
        |%
        ++  f  ~/  %f  |=(l=* ?@(l 0 (f +.l)))
        --
      (f:cor s)
      :-  %ring2
      =>  *
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %rb  ~  ~
        |%
        ++  f  ~/  %f  |=(l=* ?@(l 0 (f (g +.l))))
        ++  g  ~/  %g  |=(l=* ?@(l 1 (g -.l)))
        --
      (f:cor s)
      :-  %ring3
      =>  *
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %rc  ~  ~
        |%
        ++  p  ~/  %p  |=(x=* ?@(x 0 (q +.x)))
        ++  q  ~/  %q  |=(x=* ?@(x 1 (p -.x)))
        --
      (p:cor s)
      :-  %ring4
      =>  *[* * *]
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %rd  ~  ~
        |%
        ++  a  ~/  %a  |=(s=[i=* j=* k=*] ?@(i.s j.s (b [j.s k.s -.i.s])))
        ++  b  ~/  %b  |=(s=[i=* j=* k=*] ?@(j.s k.s (c [k.s +.j.s i.s])))
        ++  c  ~/  %c  |=(s=[i=* j=* k=*] ?@(k.s i.s (a [i.s j.s -.k.s])))
        --
      (a:cor s)
      :-  %ring5
      =>  *
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %re  ~  ~
        |%
        ++  f  ~/  %f  |=(x=* ?@(x 0 ?@(-.x (f +.x) (h -.x))))
        ++  h  |=(x=* ?@(x 1 (f [+.x -.x])))
        --
      (f:cor s)
      :-  %ring6
      =>  *[[* *] [* *]]
      !=
      =/  s  .
      =/  cor
        =>  ~
        ~%  %rf  ~  ~
        |%
        ++  p  ~/  %p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s (p [[b.s a.s] [+.b.s c.s]])))
        ++  q  ~/  %q  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.d.s (p s)))
        --
      (q:cor s)
  ==
|-  ^-  @
?~  cases  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''

if '--ring' in sys.argv:
    open(os.path.join(out, 'ck.hoon'), 'w').write(RING)
    sys.exit(0)

if '--meet' in sys.argv:
    sys.path.insert(0, D)
    import sccfall
    open(os.path.join(out, 'cases.txt'), 'w').write(MEET)
    ck = sccfall.driver(sccfall.readcases(os.path.join(out, 'cases.txt')))
    assert ck.count('?~  cases  0\n') == 1
    ck = ck.replace('?~  cases  0\n', '''?~  cases
  =/  shapes=(list need-ordered)
    :~  %s
    ==
  =/  l  shapes
  |-  ^-  @
  ?~  l  0
  =/  r  shapes
  |-  ^-  @
  ?~  r  ^$(l t.l)
  ~&  ^-(* [%%ms i.l i.r (meet-sure i.l i.r)])
  $(r t.r)
''' % '\n        '.join(shapes()))
    open(os.path.join(out, 'ck.hoon'), 'w').write(ck)
    sys.exit(0)

ck = CASES + r'''
|-  ^-  @
?~  cases  0
~&  ^-(* [%case nam.i.cases])
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  [8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''
open(os.path.join(out, 'ck.hoon'), 'w').write(ck)
