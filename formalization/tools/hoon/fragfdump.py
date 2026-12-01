#!/usr/bin/env python3
# Phase F on the real compiler (track C16, README Gaps 12 item 12 (u)): which registers the
# fills read that later parts put in front of a run's fresh lazy blocks.
#   fragfdump.py OUTDIR         writes OUTDIR/lib.hoon (instrumented copy) and OUTDIR/ck.hoon
#   RUNHOON_LIB=OUTDIR/lib.hoon tools/hoon/runhoon.sh OUTDIR/ck.hoon 900 > out.txt
#   fragfdump.py --check out.txt
# The copy prints after EVERY `+run:comp` (mode `%run` only is read by the check)
#   [%rn mode nomm goal re0 bo0 nex re1 bo1 bl cond]
# (the goal, the state's counters before, the result, the counters, all blocks and `cond`
# after), and the driver compiles the whole-subject version of each formula (subject unknown)
# and prints `[%case fol]` before it.  A case has several compiles (the harness evaluates
# twice); the counters only grow within one, so a drop starts the next, and a compile's last
# record is its root's.
#
# The check, per run X with a fresh lazy label o (an entry of X's result, o >= bo0): the ops
# that the REST of the compile put in front of X's block at o (the root's final block at o is
# F ++ B with B X's block, or o was re-pointed by +fork: then every op on the paths from o to
# the block that got B), and each register they READ before writing it, unproxied by the final
# `cond`.  It counts the registers by where they lie for X:
#   new    >= re1                                   (made after X: what `sem` allows as `ned`)
#   sure   a register of X's result's sure need     (the x = true fills of %3 %4 %5)
#   ent    a register of an entry's need of the ROOT's result: the final pass's fill, which
#          runs in front of these ops, writes it (`+into` passes such a register through)
#   old    < re0 and no register of X's goal        (made before X, not written by X)
#   goal   a register of X's goal's sure need or of a goal entry's need, not in X's result's
#   own    in [re0, re1) and not of X's result's sure need   (X's own temporaries)
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(os.path.join(D, '..', '..', '..'))

PS = ['[4 [0 2]]', '[4 [0 1]]', '[3 [0 1]]', '[5 [0 2] [0 3]]', '[6 [5 [0 2] [0 3]] [0 2] [0 3]]',
      '[6 [3 [0 1]] [4 [0 3]] [3 [0 1]]]', '[10 [2 [0 3]] [0 1]]', '[[4 [0 2]] [3 [0 3]]]',
      '[[0 1] [4 [0 3]]]', '[7 [4 [0 2]] [3 [0 1]]]', '[0 1]', '[[0 3] [0 2]]']
QS = ['[6 [3 [0 1]] [0 2] [4 [0 1]]]',
      '[6 [3 [0 1]] [6 [5 [0 2] [0 3]] [0 2] [1 1]] [0 1]]',
      '[[0 1] [6 [3 [0 1]] [0 2] [4 [0 1]]]]',
      '[[6 [3 [0 1]] [0 2] [1 1]] [0 1]]',
      '[[6 [3 [0 1]] [0 2] [1 1]] [6 [3 [0 1]] [0 3] [4 [0 1]]]]',
      '[7 [[0 1] [0 1]] [6 [3 [0 2]] [0 6] [4 [0 3]]]]',
      '[7 [4 [0 1]] [6 [3 [0 1]] [0 2] [4 [0 1]]]]',
      '[6 [6 [3 [0 1]] [3 [0 2]] [1 0]] [0 6] [0 1]]',
      '[4 [6 [3 [0 1]] [0 2] [0 1]]]',
      '[10 [2 [6 [3 [0 1]] [0 3] [1 9]]] [6 [3 [0 1]] [0 1] [[0 1] [0 1]]]]',
      '[8 [4 [0 1]] [6 [3 [0 3]] [0 2] [[0 2] [0 3]]]]']


def gen(out):
    os.makedirs(out, exist_ok=True)
    lib = open(W + '/desk/lib/nock-compilation.hoon').read()
    old = "    |^  ^-  [next _gen]\n    ?-    nomm\n"
    new = """    |^  ^-  [next _gen]
    =/  g0  gen
    =;  res=[next _gen]
      ~&  :*  %rn  mode.gen  nomm=nomm  goal=goal  re0=re-gen.g0  bo0=bo-gen.g0  nex=-.res
              re1=re-gen.+.res  bo1=bo-gen.+.res
              bl=(sort ~(tap by blocks.+.res) |=([a=[k=@ *] b=[k=@ *]] (lth k.a k.b)))
              cond=~(tap by cond.+.res)
          ==
      res
    ?-    nomm
"""
    assert lib.count(old) == 1
    open(out + '/lib.hoon', 'w').write(lib.replace(old, new))
    fols = ['[7 %s %s]' % (p, q) for p in PS for q in QS]
    fols += ['[[7 %s %s] [0 1]]' % (p, QS[0]) for p in PS[:6]]
    fols += ['[6 [3 [7 %s %s]] [1 0] [0 1]]' % (p, QS[0]) for p in PS[:6]]
    open(out + '/ck.hoon', 'w').write("""=/  cases=(list *)
  :~  %s
  ==
|-  ^-  @
?~  cases  0
=.  nary.cache.state  ~
=.  mono.cache.state  ~
~&  [%%case i.cases]
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ i.cases) i.cases)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
""" % '\n      '.join(fols))


# ---- the check ----
def toks(s):
    return re.findall(r'\[|\]|~\[|[^\s\[\]]+', s)


def parse(tk):
    """Pretty-printed nouns with faces: nested lists of tokens."""
    pos = [0]

    def one():
        x = tk[pos[0]]; pos[0] += 1
        if x in ('[', '~['):
            xs = []
            while tk[pos[0]] != ']':
                xs.append(one())
            pos[0] += 1
            return xs
        return x
    return one()


def reg(x):
    return int(x[2:].replace('.', ''), 32) if isinstance(x, str) and x.startswith('0v') else None


def uw(x):
    # @uw atoms print in base 64 with the digits 0-9 a-z A-Z - ~
    al = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ-~'
    n = 0
    for ch in x[2:].replace('.', ''):
        n = n * 64 + al.index(ch)
    return n


def flat(x, acc):
    if isinstance(x, list):
        for y in x:
            flat(y, acc)
    else:
        acc.append(x)
    return acc


def regs_of(x):
    return {reg(a.split('=')[-1]) for a in flat(x, []) if reg(a.split('=')[-1]) is not None}


def fields(op):
    """An op or terminator `[%tag k=v ...]` -> (tag, {k: v-or-subtree})."""
    d = {}
    i = 1
    while i < len(op):
        a = op[i]
        if isinstance(a, str) and a.endswith('=') is False and '=' in a:
            k, v = a.split('=', 1)
            if v in ('', '~') and i + 1 < len(op) and isinstance(op[i + 1], list):
                d[k] = op[i + 1]; i += 2; continue
            d[k] = v
        elif isinstance(a, str) and i + 1 < len(op) and isinstance(op[i + 1], list):
            d[a] = op[i + 1]; i += 1
        i += 1
    return op[0], d


WR = {'d'}


def reads_writes(op):
    tag, d = fields(op)
    r, w = set(), set()
    for k, v in d.items():
        rs = regs_of(v)
        if tag == '%cel':
            r |= rs
        elif k in WR:
            w |= rs
        elif k in ('z', 'o', 't') and tag in ('%clq', '%eqq', '%brn', '%brz', '%hop'):
            r |= rs            # the arguments of a jump
        else:
            r |= rs
    return r, w


def get(rec, key):
    """The value after the face `key` at the top level of a record."""
    for i, a in enumerate(rec):
        if isinstance(a, str) and a == key:
            return rec[i + 1]
        if isinstance(a, str) and a.startswith(key + '='):
            v = a.split('=', 1)[1]
            if v == '~' and i + 1 < len(rec) and isinstance(rec[i + 1], list):
                return rec[i + 1]           # `key=~[ ... ]`: the tokenizer cut before the bracket
            return v if v != '' else rec[i + 1]
    return None


def lazy_parts(laz):
    """(sure need registers, [(label, sure need registers)]) of a printed need-lazy."""
    s = ' '.join(flat(laz, []))
    return s


def need_regs(sure):
    return regs_of(get(sure, 'ned') if get(sure, 'ned') is not None else sure)


def walk_lazy(laz):
    """sure need registers of the root, and the entries (label, registers) at any depth."""
    sure = get(laz, 'sure')
    root = need_regs(sure) if sure is not None else set()
    ents = []

    def kids(x):
        if not isinstance(x, list):
            return
        o = get(x, 'o'); l = get(x, 'laz')
        if o is not None and l is not None and isinstance(o, str) and o.startswith('0w'):
            r, es = walk_lazy(l)
            ents.append((uw(o), r)); ents.extend(es)
            return
        for y in x:
            kids(y)
    for key in ('fork', 'bond'):
        v = get(laz, key)
        if isinstance(v, list):
            kids(v)
    return root, ents


def blocks(rec):
    out = {}
    for b in get(rec, 'bl') or []:
        if not isinstance(b, list):
            continue
        k = get(b, 'p'); q = get(b, 'q')
        if k is None:
            continue
        body = get(q, 'body'); fin = get(q, 'fin')
        out[uw(k)] = ([x for x in (body if isinstance(body, list) else [])], fin)
    return out


def check(path):
    t = open(path).read()
    recs = [' '.join(r.split()) for r in re.split(r'\n(?=\[)', t)]
    cases, cur = [], None
    for r in recs:
        if r.startswith('[%case'):
            cur = [r, []]; cases.append(cur)
        elif r.startswith('[ %rn') or r.startswith('[%rn'):
            tk = toks(r)
            if tk.count('[') + tk.count('~[') != tk.count(']'):
                continue            # the last record of a run cut by the time limit
            rec = parse(tk)
            if rec[1] == '%run':
                # the counters only grow within one compile: a drop starts the next one
                if cur[1] and (reg(get(rec, 're1')) < reg(get(cur[1][-1], 're1')) or
                               uw(get(rec, 'bo1')) < uw(get(cur[1][-1], 'bo1'))):
                    cur = [cur[0], []]; cases.append(cur)
                cur[1].append(rec)
    tot = {'new': 0, 'sure': 0, 'ent': 0, 'old': 0, 'goal': 0, 'own': 0}
    nlab = nrep = 0
    shown = {'old': 0, 'goal': 0, 'own': 0}
    first = {}
    for name, rs in cases:
        if not rs:
            continue
        root = rs[-1]
        fb = blocks(root)
        cond = {}
        for c in get(root, 'cond') or []:
            if isinstance(c, list):
                p = reg(get(c, 'p')); q = get(c, 'q')
                cond[p] = reg(get(q, 'def'))

        rent = set()
        rnex = get(root, 'nex')
        if isinstance(rnex, list) and rnex[0] == '%next':
            for _, r in walk_lazy(get(rnex, 'laz'))[1]:
                rent |= r

        def unp(x):
            while x in cond:
                x = cond[x]
            return x
        for X in rs:
            goal = get(X, 'goal'); nex = get(X, 'nex')
            if not (isinstance(nex, list) and nex[0] == '%next'):
                continue
            re0 = reg(get(X, 're0')); re1 = reg(get(X, 're1')); bo0 = uw(get(X, 'bo0'))
            sure, ents = walk_lazy(get(nex, 'laz'))
            gsure, gents = (walk_lazy(get(goal, 'laz')) if isinstance(goal, list) and goal[0] == '%next'
                            else (set(), []))
            greg = set(gsure)
            for _, r in gents:
                greg |= r
            xb = blocks(X)
            for (o, need) in ents:
                if o < bo0 or o not in xb:
                    continue
                nlab += 1
                B, fin = xb[o]
                # the ops in front: follow from o until a block whose body ends with B and fin
                seen, front, todo, ok = set(), [], [o], False
                while todo:
                    k = todo.pop()
                    if k in seen or k not in fb:
                        continue
                    seen.add(k)
                    body, f = fb[k]
                    if f == fin and len(body) >= len(B) and body[len(body) - len(B):] == B:
                        front.append(body[:len(body) - len(B)]); ok = True
                        continue
                    front.append(body + [f])
                    todo.extend(uw(a) for a in flat(f, []) if a.startswith('0w') or a.startswith('there=0w')
                                for a in [a.split('=')[-1]])
                if len(seen) > 1:
                    nrep += 1
                assert ok, (name, o)
                for ops in front:
                    wr = set()
                    for op in ops:
                        if not isinstance(op, list):
                            continue
                        r, w = reads_writes(op)
                        for x in r - wr:
                            y = unp(x)
                            if y >= re1:
                                kind = 'new'
                            elif y in sure:
                                kind = 'sure'
                            elif y in rent:
                                kind = 'ent'
                            elif y < re0 and y not in greg:
                                kind = 'old'
                            elif y in greg:
                                kind = 'goal'
                            else:
                                kind = 'own'
                            tot[kind] += 1
                            first.setdefault(kind, name)
                            if kind in shown and shown[kind] < 3:
                                shown[kind] += 1
                                print(kind, name, 'run', ' '.join(flat(get(X, 'nomm'), []))[:80], 'label', o,
                                      'reads', y, 're0', re0, 're1', re1, 'sure', sorted(sure), 'goal', sorted(greg))
                        wr |= w
    # `GrowU.new` from the empty state (`JumpsU` of `CompGrowU.lean`, the rank `upRk` of the top):
    # a block k jumps down to a block that, if it hops up, hops below k; or hops up to a block
    # that does not hop up
    bad, wit = 0, None
    for name, rs in cases:
        if not rs:
            continue
        fb = blocks(rs[-1])

        def jumps(f):
            return [uw(a.split('=')[-1]) for a in flat(f, []) if a.split('=')[-1].startswith('0w')]

        def up(k):
            f = fb[k][1]
            return [j for j in jumps(f) if f[0] == '%hop' and j > k] if k in fb else []
        ok = True
        for k, (_, f) in fb.items():
            for j in jumps(f):
                down = j < k and all(u < k for u in up(j))
                hopup = f[0] == '%hop' and k < j and not up(j)
                if not (down or hopup):
                    ok = False
                    wit = wit or (name, k, j, up(j))
        bad += not ok
    print('compiles whose blocks break JumpsU', bad, 'first (case, block, jumps to, which hops up to)', wit)
    print('compiles', len(cases), 'fresh lazy labels', nlab, 're-pointed', nrep, 'reads', tot)
    for k, v in first.items():
        print('first', k, v)


if __name__ == '__main__':
    if sys.argv[1] == '--check':
        check(sys.argv[2])
    else:
        gen(sys.argv[1])
