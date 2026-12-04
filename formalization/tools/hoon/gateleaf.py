#!/usr/bin/env python3
"""gateleaf.py (track N8, 2026-12-04; LEDGER 10 rows 14 to 24, the gate record under `hT.env`): the
three STATE-FACT leaves of the gate record (`GateLeaves.ana`, `GateLeaves.means`,
`TableLeaves.trap`, `lemmas/Glue/GateTableLeaves.lean`), executed at EVERY state the registered
corpus reaches (`regcorpus.py`, read as a library: its cases, its driver head), over EVERY entry
of `code.long-ska` of that state (the leaves ask less: `means` only at the gate's key).

  gateleaf.py --driver OUT.hoon [--cases a,b,..] [--small]   the driver, for the PLAIN library:
        `heavy.sh 4G tools/hoon/runhoonreg.sh OUT.hoon 3000`
  gateleaf.py --sum out.txt                                  the table (committed: gateleaf.txt)

The state is checked after the `+ska-poke` of each case (the state of a `%full` at which the gate
`+compile-unary` runs; `+scc-of` and the compile do not write `code` or `calls`), then the case
is compiled as regcorpus.py's driver does, so every state is a poke's own.

What each leaf asks, and the print `[%n8 case keys ..]` (one per state):
  trap   `TrapCalls`: the bell of the trap of EVERY `%mean` node of an entry's nomm (constant
         `k` or not) is in `calls.long-ska` of the entry's bell.
           nt   `%mean` nodes            nk   of them with a constant (`k` is `[~ u]`)
           tin  traps in `calls`         kin  of them constant
  means  at a HINTED key of the gate, the trap bell of every CONSTANT `%mean` has a code entry.
         (At a `%mean` with no constant it asks nothing: `meanBells` lists the bell only where
         `k` is a constant; `+compile-unary` turns such a `%mean` into a plain `%11`, line 4344.)
         Checked for every `%mean` of every entry:
           tcode  traps with a code entry   kcode  of them constant
  ana    `CodeAna` (`lemmas/Compiler/CompSofCode.lean`), per entry `[b e]`:
         (1) no `%10` at axis `0` (`NoAx0`, what the proofs read of `FolMade`):
               nax    `%10` nodes at axis `0`
         (2) every callee on the product path (`sfBells`) has a code entry:
               nsf    such callees          sfm  of them with NO entry
         (3) `less.b` is not `%void`:      nvoid  keys with a `%void` sock
         (4) `FolMade e.nomm`: the nomm is the output of SOME run of `+fol-loop`.  Not
             executable as it stands (an existential over runs).  A NECESSARY condition is
             executed: `+fol-loop` writes the hinted formula into the node (`body` of `%11` and
             of `%mean`) and analyses THAT formula for the node's `q`, so under every hint node
             `q` has the shape of `body` (`[0 a]` gives `[%0 a]`, `[1 x]` gives `[%1 x]`, a cons
             a cons, `[7 ..]` a `%7`, `[8 ..]` and `[9 ..]` their `%7`, a call a `%2` or the
             `%7` of an inlined leaf, ..).  The entries of the table are NOT outputs of
             `+fol-loop`: they are outputs of `+know` (line 1503), which folds literals
             (`fold` is `&`: `!@(off:bake-mode & |)` and `off:bake-mode` does not exist) and
             keeps `body`.
               eh    entries with a hint node   nh  hint nodes
               ebad  entries with a node whose `q` has NOT the shape of its `body`
               nbad  places where the shape differs (innermost)
At the end, on the last state:
  [%n8m (mug b) (mug trap) in-calls has-code]   every `%mean` with NO constant
  [%n8x (mug b) size q body]                    the three smallest places of (4), raw nouns
(the driver prints raw nouns: the tags come out as numbers, `--sum` reads them)
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

TAIL = r'''  ==
::  gateleaf.py (track N8, 2026-12-04): see the header of the script.
::  the %mean nodes of a nomm: [trap-bell constant?]
=/  mbells
  |=  n=*
  ^-  (list [* ?])
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   (weld $(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
    %11  ?@  +<.n  $(n +>-.n)
         (weld $(n +<+.n) $(n +>-.n))
    %12  (weld $(n +<.n) $(n +>.n))
    %mean  =/  r  (weld $(n +<.n) $(n +>+<.n))
           [[+>-.n ?=(^ +>+>+.n)] r]
  ==
::  %10 nodes at axis 0
=/  ax0
  |=  n=*
  ^-  @ud
  ?@  n  0
  ?^  -.n  (add $(n -.n) $(n +.n))
  ?+  -.n  0
    %2   (add $(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (add $(n +<.n) $(n +>.n))
    %6   (add $(n +<.n) (add $(n +>-.n) $(n +>+.n)))
    %7   (add $(n +<.n) $(n +>.n))
    %10  (add ?:(=(0 +<-.n) 1 0) (add $(n +<+.n) $(n +>.n)))
    %11  ?@  +<.n  $(n +>-.n)
         (add $(n +<+.n) $(n +>-.n))
    %12  (add $(n +<.n) $(n +>.n))
    %mean  (add $(n +<.n) $(n +>+<.n))
  ==
::  the callees on the product path (the model's sfBells)
=/  sfb
  |=  n=*
  ^-  (list *)
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   ?@(+>+.n ~ [+>+>-.n ~])
    %6   (weld $(n +>-.n) $(n +>+.n))
    %7   $(n +>.n)
    %10  (weld $(n +<+.n) $(n +>.n))
    %11  $(n +>-.n)
    %mean  $(n +>+<.n)
  ==
::  the hint nodes: [q body]
=/  hints
  |=  n=*
  ^-  (list [* *])
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   (weld $(n +<.n) $(n +>-.n))
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
    %11  =/  r=(list [* *])  ?@(+<.n $(n +>-.n) (weld $(n +<+.n) $(n +>-.n)))
         [[+>-.n +>+.n] r]
    %12  (weld $(n +<.n) $(n +>.n))
    %mean  [[+>+<.n +>+>-.n] (weld $(n +<.n) $(n +>+<.n))]
  ==
::  where the nomm n has not the shape +fol-loop gives the formula f (innermost places);
::  ~ where it cannot be refuted (%bare, %memo, an inlined leaf)
=/  miss
  |=  [n=* f=*]
  ^-  (list [* *])
  =/  bad=(list [* *])  [[n f] ~]
  ?@  f  ?:(=(n [%0 0]) ~ bad)
  ?^  -.f
    ?.  ?=([^ *] n)  bad
    (weld $(n -.n, f -.f) $(n +.n, f +.f))
  ?+    f  ?:(=(n [%0 0]) ~ bad)
      [%0 @]  ?:(=(n f) ~ bad)
      [%1 *]  ?:(=(n f) ~ bad)
      [%2 ^ *]
    ?:  ?=([%2 * * *] n)  (weld $(n +<.n, f +<.f) $(n +>-.n, f +>.f))
    ?:  ?=([%7 * *] n)  $(n +<.n, f +<.f)
    bad
      [%3 ^]  ?.(?=([%3 *] n) bad $(n +.n, f +.f))
      [%4 ^]  ?.(?=([%4 *] n) bad $(n +.n, f +.f))
      [%5 ^ *]  ?.(?=([%5 * *] n) bad (weld $(n +<.n, f +<.f) $(n +>.n, f +>.f)))
      [%6 ^ * *]
    ?.  ?=([%6 * * *] n)  bad
    :(weld $(n +<.n, f +<.f) $(n +>-.n, f +>-.f) $(n +>+.n, f +>+.f))
      [%7 ^ *]  ?.(?=([%7 * *] n) bad (weld $(n +<.n, f +<.f) $(n +>.n, f +>.f)))
      [%8 ^ *]  $(f [%7 [+<.f [0 1]] +>.f])
      [%9 @ ^]  $(f [%7 +>.f %2 [%0 1] %0 +<.f])
      [%10 [@ *] ^]
    ?:  =(0 +<-.f)  ?:(=(n [%0 0]) ~ bad)
    ?.  ?=([%10 [@ *] *] n)  bad
    ?.  =(+<-.n +<-.f)  bad
    (weld $(n +<+.n, f +<+.f) $(n +>.n, f +>.f))
      [%11 @ ^]
    ?:  =(%bare +<.f)  ~
    ?.  ?=([%11 @ * *] n)  bad
    ?.  =(+<.n +<.f)  bad
    $(n +>-.n, f +>.f)
      [%11 [@ ^] *]
    ?:  =(%memo +<-.f)  ~
    ?:  ?=([%11 [@ *] * *] n)
      ?.  =(+<-.n +<-.f)  bad
      (weld $(n +<+.n, f +<+.f) $(n +>-.n, f +>.f))
    ?:  ?=([%mean * * * * *] n)
      ?.  =(%mean +<-.f)  bad
      (weld $(n +<.n, f +<+.f) $(n +>+<.n, f +>.f))
    bad
      [%11 [^ ^] *]  $(f [%11 [%$ +<+.f] +>.f])
      [%12 ^ *]  ?.(?=([%12 * *] n) bad (weld $(n +<.n, f +<.f) $(n +>.n, f +>.f)))
  ==
=/  leaf
  |=  [nam=@tas ls=_long-ska.state]
  ^-  @
  =/  ents=(list [b=bell e=code-entry])  ~(tap by code.ls)
  =/  cod=(map * *)  code.ls
  =|  $:  nt=@ud  nk=@ud  tin=@ud  kin=@ud  tcode=@ud  kcode=@ud
          nax=@ud  nsf=@ud  sfm=@ud  nvoid=@ud  eh=@ud  nh=@ud  ebad=@ud  nbad=@ud
      ==
  |-  ^-  @
  ?~  ents
    ~&  ^-  *
        [%n8 nam ~(wyt by code.ls) nt nk tin kin tcode kcode nax nsf sfm nvoid eh nh ebad nbad]
    0
  =/  nm=*  nomm.e.i.ents
  =/  mb=(list [* ?])  (mbells nm)
  =/  cs=(set *)  (~(gut by calls.ls) b.i.ents ~)
  =/  hs=(list [* *])  (hints nm)
  =/  bd=(list [* *])  (zing (turn hs miss))
  =/  sf=(list *)  (sfb nm)
  %=  $
    ents   t.ents
    nt     (add nt (lent mb))
    nk     (add nk (lent (skim mb |=([m=* c=?] c))))
    tin    (add tin (lent (skim mb |=([m=* c=?] (~(has in cs) m)))))
    kin    (add kin (lent (skim mb |=([m=* c=?] &(c (~(has in cs) m))))))
    tcode  (add tcode (lent (skim mb |=([m=* c=?] (~(has by cod) m)))))
    kcode  (add kcode (lent (skim mb |=([m=* c=?] &(c (~(has by cod) m))))))
    nax    (add nax (ax0 nm))
    nsf    (add nsf (lent sf))
    sfm    (add sfm (lent (skip sf |=(m=* (~(has by cod) m)))))
    nvoid  ?:(?=(%void less.b.i.ents) +(nvoid) nvoid)
    eh     ?~(hs eh +(eh))
    nh     (add nh (lent hs))
    ebad   ?~(bd ebad +(ebad))
    nbad   (add nbad (lent bd))
  ==
|-  ^-  @
?~  cases
  =/  ls  long-ska.state
  =/  ents=(list [b=bell e=code-entry])  ~(tap by code.ls)
  =/  cod=(map * *)  code.ls
  =|  wit=(list [siz=@ud b=@ n=* f=*])
  |-  ^-  @
  ?~  ents
    =/  srt  (sort wit |=([x=[siz=@ud b=@ n=* f=*] y=[siz=@ud b=@ n=* f=*]] (lth siz.x siz.y)))
    =/  top  (scag 3 srt)
    |-  ^-  @
    ?~  top  0
    ~&  ^-  *  [%n8x b.i.top siz.i.top n.i.top f.i.top]
    $(top t.top)
  =/  nm=*  nomm.e.i.ents
  =/  cs=(set *)  (~(gut by calls.ls) b.i.ents ~)
  =/  mb=(list [* ?])  (skip (mbells nm) |=([m=* c=?] c))
  =/  mu=@  (mug b.i.ents)
  =/  pr
    |-  ^-  @
    ?~  mb  0
    ~&  ^-  *  [%n8m mu (mug -.i.mb) (~(has in cs) -.i.mb) (~(has by cod) -.i.mb)]
    $(mb t.mb)
  =/  bd=(list [* *])  (zing (turn (hints nm) miss))
  %=  $
    ents  t.ents
    wit   (weld (turn bd |=([n=* f=*] [(met 3 (jam [n f])) mu n f])) wit)
  ==
~&  ^-(* [%case nam.i.cases])
=/  fol=*  fol.i.cases
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [bus.i.cases ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=/  lf=@  (leaf nam.i.cases long-ska.state)
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''

COLS = ['keys', 'nt', 'nk', 'tin', 'kin', 'tcode', 'kcode', 'nax', 'nsf', 'sfm', 'nvoid', 'eh', 'nh', 'ebad', 'nbad']


def num(x):
    return int(x.replace('.', ''))


def cord(n):
    out = ''
    while n:
        out += chr(n & 255)
        n >>= 8
    return out


def summ(path):
    """`~&` of a raw noun prints the tags as numbers: `%n8` 14.446, `%n8m` 7.157.870, `%n8x` 7.878.766."""
    lines = [l.strip() for l in open(path).read().split('\n')]
    rows, mean, wit = [], [], []
    for i, l in enumerate(lines):
        m = re.match(r'\[14\.446 (\S+) (.*)\]$', l)
        if m:
            rows.append((cord(num(m.group(1))), [num(x) for x in m.group(2).split()]))
            continue
        m = re.match(r'\[7\.157\.870 (\S+) (\S+) (\S+) (\S+)\]$', l)
        if m:
            mean.append((num(m.group(1)), num(m.group(2)), m.group(3) == '0', m.group(4) == '0'))
            continue
        if l.startswith('[7.878.766') or l.startswith('[ 7.878.766'):
            j = i + 1
            while j < len(lines) and not re.match(r'\[ ?7\.878\.766|\[14\.446|\[1\.702\.060\.387|\[7\.157\.870|exit', lines[j]):
                j += 1
            wit.append(' '.join(' '.join(lines[i:j]).split()))
    # runhoonreg.sh evaluates the driver twice: keep the first evaluation
    names = [r[0] for r in rows]
    if len(rows) % 2 == 0 and rows[:len(rows) // 2] == rows[len(rows) // 2:]:
        rows = rows[:len(rows) // 2]
        mean = mean[:len(mean) // 2]
        wit = wit[:len(wit) // 2]
    print('gateleaf.py --sum, 2026-12-04 (track N8): the state-fact leaves at every state of the registered corpus')
    print('(one row per state, after the `+ska-poke` of the case; every entry of `code.long-ska` of that state)')
    print()
    print('%-7s' % 'case' + ''.join('%7s' % c for c in COLS))
    for n, v in rows:
        assert len(v) == len(COLS), (n, v)
        print('%-7s' % n + ''.join('%7d' % x for x in v))
    print()
    d = lambda k: [dict(zip(COLS, v))[k] for _, v in rows]
    print('states %d; trap: missing from `calls` (nt - tin), worst state: %d; means: traps with no code entry'
          ' (nt - tcode), worst state: %d' % (len(rows), max(a - b for a, b in zip(d('nt'), d('tin'))),
                                              max(a - b for a, b in zip(d('nt'), d('tcode')))))
    print('ana: `%%10` at axis 0, worst state: %d; product-path callees with no entry, worst state: %d; `%%void`'
          ' keys, worst state: %d' % (max(d('nax')), max(d('sfm')), max(d('nvoid'))))
    print('ana (4), the necessary condition of `FolMade`: entries with a hint node whose `q` has not the shape of'
          ' its `body`: first state with one: %s; last state: %d of %d entries with a hint node (%d places)'
          % (next((n for n, v in rows if dict(zip(COLS, v))['ebad']), 'none'), d('ebad')[-1], d('eh')[-1], d('nbad')[-1]))
    print()
    print('`%%mean` with NO constant on the last state: %d; trap in `calls`: %d; trap has a code entry: %d'
          % (len(mean), sum(1 for m in mean if m[2]), sum(1 for m in mean if m[3])))
    for m in mean:
        print('  bell %d trap %d in-calls %s has-code %s' % m)
    print()
    print('the smallest places of (4) on the last state, `[%n8x (mug bell) bytes q body]`:')
    for w in wit:
        print('  ' + w[:600])


if __name__ == '__main__':
    if sys.argv[1] == '--driver':
        import regcorpus as RC
        names = list(RC.DEFAULT)
        if '--small' in sys.argv:
            names = list(RC.SMALLSET)
        if '--cases' in sys.argv:
            names = sys.argv[sys.argv.index('--cases') + 1].split(',')
        out = RC.driver(names)
        assert out.endswith(RC.DRIVER_TAIL)
        open(sys.argv[2], 'w').write(out[:-len(RC.DRIVER_TAIL)] + TAIL)
    elif sys.argv[1] == '--sum':
        summ(sys.argv[2])
    else:
        raise SystemExit(__doc__)
