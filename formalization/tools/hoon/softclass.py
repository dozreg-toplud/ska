#!/usr/bin/env python3
"""softclass.py (track K24, 2026-12-04): which one-bell compiles of the corpus with a soft event
have a nomm of the SHAPE of the class `SoftChainOk2` (`lemmas/Compiler/CompRunSoftChain2.lean`,
the class of the soft-shape link `comp_run_softChain2`).

  softclass.py tools/hoon/scchintdump.txt [-v]      (from `formalization/`; tally in softclass.txt)

Read: the dump `scchintdump.txt` (the `%dn` record of a bell holds the nomm `+run` got and whether
`soft.gen` was empty after the run; `%dz` its blocks) and `onecallee.txt` (the one-bell compiles).
The run of a one-bell compile is under `%done`, so the question is `SoftChainOk2 .. true msup n`:

  dn  [%2 [%0 1] [%1 f] ~ b ~]   member (track K27: under any goal; not under `%done` the class asks
                                 that the callee is not pure, `env.pure b = false`, counted here)
  dn  [%7 p q]                   q at dn, p at `|`
  dn  [%11 tag q]                tag not `hint-static`, q at dn
  dn  [%11 [tag h] q]            tag not `hint-dynamic`, h `safe-nomm`, q at dn
  dn  [%11 [tag h] q]            (track K30) tag `hint-dynamic` (kept): q and h at `|`
  dn  [p q]                      p and q at `|`
  dn  [%10 [a v] q]              a not 0, v and q at `|`
  dn  [%0 a], [%1 k]             member
  anything else                  not a member

NOT decided here (hypotheses of the class that are not about the shape of the nomm): at the soft
call `SoftCallOk` (nouns of the pill's tables), and for a soft call not under `%done` that the
callee is impure.  (Track K27: the `GRes` of the soft call and `MedeKeepS k` at a `%1` are theorems
of track S1 and no longer clauses.)  The script counts the `%1` leaves at `|` per member.
"""
import os, re, sys, resource

resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
D = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(D, 'sccreal.py')).read()
PATH = sys.argv[1]
VERB = '-v' in sys.argv[2:]
_argv = sys.argv
sys.argv = ['x', '--none']
exec(src[:src.index("\nif sys.argv[1] ==")])
sys.argv = _argv


def cd(x):
    return sum(ord(c) << (8 * k) for k, c in enumerate(x))


STATIC = {cd(t) for t in ('bout', 'xray')}
DYNAMIC = STATIC | {cd(t) for t in ('spin', 'jinx', 'live', 'hunk', 'hand', 'lose', 'mean', 'spot', 'slog')}
SAFEMEMO = None      # `hint-safe-memo` is not needed: a clue that is not `[%1 k]` is reported


def safe_nomm(n):
    """The cases of `safeNomm` that need no tag table: `%1` and conses of them."""
    h, t = n
    if isinstance(h, tuple):
        return safe_nomm(h) and safe_nomm(t)
    return h == 1


def ok(dn, n, st):
    """None if `n` is a member at `dn`, else the first reason it is not."""
    if not isinstance(n, tuple):
        return 'not a nomm'
    h, t = n
    if isinstance(h, tuple):
        return ok(False, h, st) or ok(False, t, st)
    if h == 0:
        return None
    if h == 1:
        if not dn:
            st['n1next'] += 1
        return None
    if h == 2:
        p, (q, info) = t
        if info == 0:
            return '%2 indirect'
        if info[1][1] != 0:
            return '%2 direct with a memo key'
        if not (p == (0, 1) and not isinstance(q[0], tuple) and q[0] == 1):
            return '%2 direct, not [%0 1] [%1 f]'
        st['call'] += 1
        if not dn:
            st['callnext'] += 1
        return None
    if h == 7:
        return ok(dn, t[1], st) or ok(False, t[0], st)
    if h == 10:
        if t[0][0] == 0:
            return '%10 at axis 0'
        return ok(False, t[0][1], st) or ok(False, t[1], st)
    if h == 11:
        if isinstance(t[0], tuple):
            tag, clue = t[0]
            if tag in DYNAMIC:
                # the kept hint runs q and the clue under %next goals (track K30: a clause of the class)
                st['kept'] += 1
                return ok(False, t[1][0], st) or ok(False, clue, st)
            if not safe_nomm(clue):
                return '%11 cell tag, clue not safe-nomm by shape'
            return ok(dn, t[1][0], st)
        if t[0] in STATIC:
            return '%11 atom tag kept (%' + cord(t[0]) + ')'
        return ok(dn, t[1][0], st)
    return 'case %' + (cord(h) if h > 12 else str(h))


one = set()
for l in open(os.path.join(D, 'onecallee.txt')):
    m = re.match(r'(\S+)\s+(\d+)\s+one ', l)
    if m:
        one.add((m.group(1), int(m.group(2))))

case = None
rows = {}
order = []
for e in records(PATH):
    tag = cord(e[0])
    if tag == 'case':
        case = cord(e[1])
    elif tag == 'dn':
        S_, (b, (less, (nomm, (laz, (ord_, (nedf, (nn, (sur, (o, (nosoft, rest)))))))))) = e[1]
        if (case, b) not in one or (case, b) in rows:
            continue
        rows[(case, b)] = (nosoft == 0, nomm)
        order.append((case, b))

soft = [k for k in order if not rows[k][0]]
inn = 0
keep = 0
deep = 0
kepts = 0
why = {}
for k in soft:
    st = dict(n1next=0, call=0, callnext=0, kept=0)
    r = ok(True, rows[k][1], st)
    if r is None:
        inn += 1
        keep += 1 if st['n1next'] else 0
        deep += 1 if st['callnext'] else 0
        kepts += 1 if st['kept'] else 0
    else:
        why[r] = why.get(r, 0) + 1
    if VERB:
        print('%-8s %10d  %s  (%%1 at |: %d, soft calls: %d, of them under a goal that is not %%done: %d, kept %%11 cell tags: %d)'
              % (k[0], k[1], 'member' if r is None else 'NOT: ' + r, st['n1next'], st['call'], st['callnext'], st['kept']))
print('one-bell compiles in the dump: %d, with a soft event: %d' % (len(order), len(soft)))
print('of the shape of SoftChainOk2 at dn = true: %d of %d' % (inn, len(soft)))
print('  members with a %%1 under a goal that is not %%done (MedeKeepS there is a theorem, medeKeepS_all): %d' % keep)
print('  members with a kept %%11 cell tag (track K30): %d' % kepts)
print('  members whose soft call runs under a goal that is not %%done (the class asks there that the callee is not'
      ' pure; executed, softcall.txt): %d' % deep)
for r, c in sorted(why.items()):
    print('  not a member, %d: %s' % (c, r))
