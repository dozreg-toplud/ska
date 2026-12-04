#!/usr/bin/env python3
"""voidkeys.py (track N9, 2026-12-04, TEST ONLY; LEDGER 10.3 F10): can a KEY of a table of the
state be a bell whose sock is `%void`?  `CodeAna` (`lemmas/Compiler/CompSofCode.lean`) asked
`b.less ≠ Sock.void` of every code key; no clause of the invariant kept it.

  voidkeys.py --lib IN.hoon OUT.hoon               a copy of the library with two prints (below)
  voidkeys.py --driver OUT.hoon [--cases a,b,..]   the driver:
        `RUNHOON_LIB=OUT.hoon heavy.sh 4G tools/hoon/runhoonreg.sh DRIVER.hoon 1500`
        (it also runs on the plain library: then the columns `guard` and `pop` are 0)
  voidkeys.py --sum out.txt                        the table (committed: voidkeys.txt)

The two prints of `--lib` show that an input DOES carry `%void` in the analysis:
  [%n9g s f]   the guard of the `%2` case of `+fol-loop` fires (`s`: the subject's sock is
               `%void`, `f`: the formula's): no callee bell is made there
  [%n9p ~]     `+pop` finalizes a function whose product is `%void` (it becomes `|+~`)

The driver is the head of `regcorpus.py --driver` (read as a library, not edited): the boot poke
(hoon.hoon's layers registered), some cases of the registered corpus (default `dec add turn ucore
u1`), then, ON THE SAME STATE, the inputs that carry `%void` socks in the analysis:

  vc1..vc5   the five formulas of `voidcall.hoon` (a `%6` with a never-returning branch, whose
             product is the subject of a later call)
  vscc       `voidscc.hoon` (a never-returning member of the root's SCC; the root's last run
             read its `%void` product)
  vbd1 vbd2  `bakedrop.hoon` (the fold test: `+know` folds to the branch the analysis saw as
             `%void`)
  vcol       the second poke of `collide.hoon` (a second code bell of `H` with the same bake)
and one input per place of `+fol-loop` (`+run` of `+ska-callgraph`) where a `%void` sock could
get into a bell.  `F` is the arm of the core `C = [F 0]`, the poke is `[7 [1 C] [9 2 0 1]]`,
`H = [2 [0 1] [0 1]]`; `F(C)` is the recursive call (the same identity, in progress: `%void`):
  v1    `H` called on `F(C)`: the SUBJECT of a direct call is void (the guard of the `%2` case)
  v2    `F(C)` run as a formula on `5`: the FORMULA of a call is void (the same guard)
  v3    a `%mean` hint whose clue is `F(C)`: void in the first pass, a known core in the second
        (the trap bell is made in the second pass only)
  v4    a `%memo` hint under the subject `F(C)` (the call the hint makes has a void subject)
  v5    `H` called on an EDIT whose patch is `F(C)` (`+darn:so` gives void)
  v6    `H` called on a CONS with `F(C)` (`+knit:so` gives void)
  v7    under the subject `F(C)`, `H` called on a LITERAL: the call IS made (a known subject at
        a place no execution reaches)
  v8    the ROOT is its own never-returning callee (root sock `&+C`, formula `[9 2 0 1]`): the
        root's product is void until `+pop`
  v9    the root of v8 called as a callee of a later poke (a hit of the persistent memo), and
        `H` on its product
  v10   `F` calls itself with another subject (`%rec` of `+recursive-call`: the product of the
        function in progress, void, is patched), then `H` on the product
  vhe   a chain of growing formulas past `he-threshold` (`%he`: the identity is generalized by
        `+msg-sock`), then a call on the product of the recursion
  vloop a loop over a list whose recursive product (void in the first pass) is the sample of
        two jetted gates of hoon.hoon (`add`, `dec`)
After the `+ska-poke` of each case (stage `poke`), after `+scc-of` and `+compiled-mono` of the
root (stage `full`: what a `%full` does before `+optimize`), and, for the void inputs, after a
`+scc-of` and `+compiled-nary` of EVERY code key the poke added (stage `dire`: what
`[%dire b |]` does), the driver prints `[%n9 case stage ..]`: for every table `[n void]`, the
number of bells and the number of them whose sock is `%void`:
  code    keys of `code.long-ska`          nomm   the bells INSIDE the nomms of `code` (the
                                                  `info` of every `%2`, the trap of every `%mean`)
  calls   keys of `calls.long-ska`         callm  the members of its sets
  vars    keys of `vars.long-ska`          varm   the members of its sets (the variants)
  seek    keys of `seek.long-ska`          cole   keys of `call.cole.jets.long-ska`
  memo    the `[less-code fol]` keys of `memo.long-ska`
  mid     the identities of `memo` (the subject sock)
  mprod   the products of the datums of `memo` (`+pop` turns a void product into `|+~`)
  nary mono inl sure   keys of the maps of `cache`
  inlm    the bells inside the nomms of `inl.cache`
  sccs    keys of `sccs.cache`             sccm   the members of its sets
`guard` and `pop` in the table: the prints of `--lib` during the `+ska-poke` of the case.
At the end, ONE poke that the gate cannot make: `+ska-poke` with the ROOT sock `%void` (the gate
`+poke` passes `&+sub.ovo`), on the last state: `[%n9 %vroot %poke ..]`.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

CORPUS = ['dec', 'add', 'turn', 'ucore', 'u1']
H = '[2 [0 1] [0 1]]'
ARMS = [
    ('v1', '[2 [9 2 0 1] [1 %s]]' % H),
    ('v2', '[2 [1 5] [9 2 0 1]]'),
    ('v3', '[11 [%mean [9 2 0 1]] [1 [[1 0] 0]]]'),
    ('v4', '[7 [9 2 0 1] [11 [%memo [1 0]] [4 0 1]]]'),
    ('v5', '[2 [10 [2 [9 2 0 1]] [1 [0 0]]] [1 %s]]' % H),
    ('v6', '[2 [[1 5] [9 2 0 1]] [1 %s]]' % H),
    ('v7', '[7 [9 2 0 1] [2 [1 [1 7]] [1 %s]]]' % H),
]
VOID = r'''      [%vc1 [& 0] [2 [6 [5 [1 0] [4 [1 0]]] [2 [7 [1 5] [0 2]] [1 0 1]] [1 [1 7]]] [1 [2 [0 1] [0 1]]]]]
      [%vc2 [& 0] [2 [6 [5 [1 0] [4 [1 0]]] [1 [1 7]] [2 [7 [1 5] [0 2]] [1 0 1]]] [1 [2 [0 1] [0 1]]]]]
      [%vc3 [& 0] [2 [6 [5 [1 0] [4 [1 0]]] [2 [1 5] [7 [1 5] [0 2]]] [1 [1 7]]] [1 [2 [0 1] [0 1]]]]]
      [%vc4 [& 0] [2 [6 [5 [1 0] [4 [1 0]]] [2 [0 0] [1 0 1]] [1 [1 7]]] [1 [2 [0 1] [0 1]]]]]
      [%vc5 [& 0] [2 [6 [5 [1 0] [4 [1 0]]] [0 0] [1 [1 7]]] [1 [2 [0 1] [0 1]]]]]
      [%vscc [& 0] [7 [1 [[[2 [6 [5 [1 0] [4 [1 0]]] [9 5 0 1] [1 [1 7]]] [1 [2 [0 1] [0 1]]]] [8 [9 4 0 1] [9 5 0 3]]] 0]] [9 4 0 1]]]
      [%vbd1 [& 0] [7 [1 [[[2 [6 [1 0] [[1 [[3 0] 5]] [9 5 0 1]] [1 [[[1 7] 5] 9]]] [1 [2 [0 1] [0 4]]]] [8 [9 4 0 1] [9 5 0 3]]] 0]] [9 4 0 1]]]
      [%vbd2 [& 0] [7 [1 [[[2 [6 [5 [1 0] [1 0]] [[1 [[3 0] 5]] [9 5 0 1]] [1 [[[1 7] 5] 9]]] [1 [2 [0 1] [0 4]]]] [8 [9 4 0 1] [9 5 0 3]]] 0]] [9 4 0 1]]]
      :+  %vcol  [& hc]
      =>  hc
      [7 [[1 [[3 0] 5]] !=((dec 40))] [2 [0 1] [1 [2 [0 1] [0 4]]]]]
''' + ''.join('      [%%%s [& 0] [7 [1 [%s 0]] [9 2 0 1]]]\n' % a for a in ARMS) + r'''      [%v8 [& [[9 2 0 1] 0]] [9 2 0 1]]
      [%v9 [& 0] [2 [2 [1 [[9 2 0 1] 0]] [1 [9 2 0 1]]] [1 [2 [0 1] [0 1]]]]]
      [%v10 [& 0] [7 [1 [[2 [9 2 [10 [3 [4 0 3]] [0 1]]] [1 [2 [0 1] [0 1]]]] 0]] [9 2 0 1]]]
      :+  %vhe  bus
      =>  [s=** hc]
      !=
      =/  f
        |=  [n=@ a=*]
        ^-  *
        ?:  =(0 n)  .*(0 a)
        =/  r  $(n (dec n), a [7 a 0 1])
        .*(r [4 0 1])
      (f 40 [0 1])
      :+  %vloop  bus
      =>  [s=*(list @) hc]
      !=
      |-  ^-  @
      ?~  s  0
      =/  r  $(s t.s)
      (dec (add r 2))
'''
VNAMES = ['vc1', 'vc2', 'vc3', 'vc4', 'vc5', 'vscc', 'vbd1', 'vbd2', 'vcol'] + [a[0] for a in ARMS] + \
         ['v8', 'v9', 'v10', 'vhe', 'vloop']

TAIL = r'''  ==
::  voidkeys.py (track N9, 2026-12-04): see the header of the script.
=/  dire=(set @tas)
  (silt `(list @tas)`~[VNAMES])
::  every bell inside a nomm (raw noun): the info of a %2, the trap of a %mean
=/  nbells
  |=  n=*
  ^-  (list *)
  ?@  n  ~
  ?^  -.n  (weld $(n -.n) $(n +.n))
  ?+  -.n  ~
    %2   =/  r=(list *)  (weld $(n +<.n) $(n +>-.n))
         ?@(+>+.n r [+>+>-.n r])
    %3   $(n +.n)
    %4   $(n +.n)
    %5   (weld $(n +<.n) $(n +>.n))
    %6   (weld $(n +<.n) (weld $(n +>-.n) $(n +>+.n)))
    %7   (weld $(n +<.n) $(n +>.n))
    %10  (weld $(n +<+.n) $(n +>.n))
    %11  ?@  +<.n  $(n +>-.n)
         (weld $(n +<+.n) $(n +>-.n))
    %12  (weld $(n +<.n) $(n +>.n))
    %mean  [+>-.n (weld $(n +<.n) $(n +>+<.n))]
  ==
::  [bells void-bells] of a list of bells (raw nouns)
=/  cv
  |=  l=(list *)
  ^-  [@ud @ud]
  :-  (lent l)
  (lent (skim l |=(b=* &(?=(^ b) =(%void -.b)))))
::  the same of a list of socks
=/  sv
  |=  l=(list *)
  ^-  [@ud @ud]
  [(lent l) (lent (skim l |=(s=* =(%void s))))]
=/  mems
  |=  m=(map bell (set bell))
  ^-  (list *)
  (zing (turn ~(val by m) |=(s=(set bell) `(list *)`~(tap in s))))
=/  tabs
  |=  [nam=@tas stage=@tas ls=_long-ska.state ca=_cache.state]
  ^-  @
  =/  mm=(list [id=identity =datum])
    (zing (turn ~(val by memo.ls) |=(m=(map sock [id=identity =datum]) ~(val by m))))
  ~&  :*  %n9  nam  stage
          code=(cv ~(tap in ~(key by code.ls)))
          nomm=(cv (zing (turn ~(val by code.ls) |=(e=code-entry (nbells nomm.e)))))
          calls=(cv ~(tap in ~(key by calls.ls)))
          callm=(cv (mems calls.ls))
          vars=(cv ~(tap in ~(key by vars.ls)))
          varm=(cv (mems vars.ls))
          seek=(cv ~(tap in ~(key by seek.ls)))
          cole=(cv ~(tap in ~(key by call.cole.jets.ls)))
          ^=  memo
          %-  sv
          %-  zing
          %+  turn  ~(val by memo.ls)
          |=(m=(map sock [id=identity =datum]) `(list *)`~(tap in ~(key by m)))
          mid=(sv (turn mm |=([id=identity =datum] `*`more.id)))
          mprod=(sv (turn mm |=([id=identity =datum] `*`prod.datum)))
          nary=(cv ~(tap in ~(key by nary.ca)))
          mono=(cv ~(tap in ~(key by mono.ca)))
          inl=(cv ~(tap in ~(key by inl.ca)))
          sure=(cv ~(tap in ~(key by sure.ca)))
          inlm=(cv (zing (turn ~(val by inl.ca) |=(n=nomm (nbells n)))))
          sccs=(cv ~(tap in ~(key by sccs.ca)))
          sccm=(cv (mems sccs.ca))
      ==
  0
|-  ^-  @
?~  cases
  ::  the poke the gate cannot make: the root sock %void
  ~&  [%case %vroot]
  =^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
    (ska-poke [%void [9 2 0 1]] long-ska.state ~(key by jets-hot.state))
  ~&  [%n9root void=?=(%void less.func)]
  (tabs %vroot %poke long-ska.state cache.state)
~&  ^-(* [%case nam.i.cases])
=/  fol=*  fol.i.cases
=/  old=(set bell)  ~(key by code.long-ska.state)
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [bus.i.cases ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=/  t1=@  (tabs nam.i.cases %poke long-ska.state cache.state)
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
=/  t2=@  (tabs nam.i.cases %full long-ska.state cache.state)
?.  (~(has in dire) nam.i.cases)  $(cases t.cases)
=/  new=(list bell)  ~(tap in (~(dif in ~(key by code.long-ska.state)) old))
~&  [%n9new nam.i.cases (lent new)]
=.  state
  |-  ^+  state
  ?~  new  state
  =^  sc=(set bell)  sccs.cache.state
    (scc-of i.new calls.long-ska.state sccs.cache.state)
  =^  s=straight  cache.state  (compiled-nary i.new sc)
  $(new t.new)
=/  t3=@  (tabs nam.i.cases %dire long-ska.state cache.state)
$(cases t.cases)
'''.replace('VNAMES', ' '.join('%' + n for n in VNAMES))

A_GUARD = """      ?:  |(?=(%void sock.prod.s) ?=(%void sock.prod.f))
"""
P_GUARD = """        ~&  [%n9g ?=(%void sock.prod.s) ?=(%void sock.prod.f)]
"""
A_POP = """    =/  d=datum   (git-g g.st top)
"""
P_POP = """    ~?  ?=(%void prod.d)  [%n9p ~]
"""


def lib(src, dst):
    t = open(src).read()
    for a, p in ((A_GUARD, P_GUARD), (A_POP, P_POP)):
        assert t.count(a) == 1, a
        t = t.replace(a, a + p)
    open(dst, 'w').write(t)


COLS = ['code', 'nomm', 'calls', 'callm', 'vars', 'varm', 'seek', 'cole', 'memo', 'mid', 'mprod',
        'nary', 'mono', 'inl', 'sure', 'inlm', 'sccs', 'sccm']


def num(x):
    return int(x.replace('.', ''))


def summ(path):
    text = ' '.join(open(path).read().split()) + ' '
    rows, news, g, pp = [], dict(), [0, 0, 0], 0
    pat = (r'\[%n9g (%\.[yn]) (%\.[yn])\]|\[%n9p ~\]|\[%n9new %(\S+) ([0-9.]+)\]'
           r'|\[ ?%n9 %(\S+) %(\S+) (.*?)\] (?=\[|exit|$)')
    for m in re.finditer(pat, text):
        if m.group(0).startswith('[%n9g'):
            g[0] += 1
            g[1] += m.group(1) == '%.y'
            g[2] += m.group(2) == '%.y'
        elif m.group(0).startswith('[%n9p'):
            pp += 1
        elif m.group(3):
            news[m.group(3)] = num(m.group(4))
        else:
            vals = {}
            for c in COLS:
                mm = re.search(r'\b%s=\[([0-9.]+) ([0-9.]+)\]' % c, m.group(7))
                assert mm, (c, m.group(7)[:200])
                vals[c] = (num(mm.group(1)), num(mm.group(2)))
            if m.group(6) == 'poke':
                vals['guard'], vals['pop'] = tuple(g), pp
                g, pp = [0, 0, 0], 0
            rows.append((m.group(5), m.group(6), vals))
    # runhoonreg.sh may evaluate the driver twice: keep the first evaluation
    h = len(rows) // 2
    if len(rows) % 2 == 0 and rows[:h] == rows[h:]:
        rows = rows[:h]
    root = re.search(r'\[%n9root void=(%\.[yn])\]', text)
    print('voidkeys.py --sum, 2026-12-04 (track N9): bells with the sock `%void` in every table of the state')
    print('(one row per state: after the `+ska-poke` of the case, after its `+compiled-mono`, and for the void')
    print('inputs after a `+compiled-nary` of every code key the poke added; a cell is `bells/void`;')
    print('`guard` `n(s,f)`: the guard of the `%2` case fired n times during the poke, s times with a void')
    print('subject, f with a void formula; `pop`: functions finalized with a void product; `new`: code keys added)')
    print()
    line = lambda nam, stage, vals: '%-6s %-5s' % (nam, stage) + ''.join('%8s' % ('%d/%d' % vals[c]) for c in COLS)
    print('%-6s %-5s' % ('case', 'stage') + ''.join('%8s' % c for c in COLS) + '  guard      pop  new')
    worst = dict((c, 0) for c in COLS)
    tg, tp = 0, 0
    for nam, stage, vals in rows:
        if nam == 'vroot':
            continue
        ex = ''
        if stage == 'poke':
            ex = '  %-10s %-4d' % ('%d(%d,%d)' % vals['guard'], vals['pop'])
            tg += vals['guard'][0]
            tp += vals['pop']
        if stage == 'dire' and nam in news:
            ex = '  %-10s %-4s %d' % ('', '', news[nam])
        print(line(nam, stage, vals) + ex)
        for c in COLS:
            worst[c] = max(worst[c], vals[c][1])
    reached = [r for r in rows if r[0] != 'vroot']
    quiet = [r[0] for r in reached if r[1] == 'poke' and r[0] in VNAMES and r[2]['guard'][0] + r[2]['pop'] == 0]
    print()
    print('states %d (cases %d, of them void inputs %d); the guard fired %d times, `+pop` met a void product %d times'
          % (len(reached), len(set(r[0] for r in reached)), len(set(r[0] for r in reached if r[1] == 'dire')), tg, tp))
    print('void inputs at which neither print appeared (no `%%void` seen there): %s' % (' '.join(quiet) or 'none'))
    print('void bells, worst state, per table:')
    print('  ' + ' '.join('%s %d' % (c, worst[c]) for c in COLS))
    print('  (every table but `mprod` holds bells or subject socks; `mprod` counts products)')
    print()
    print('NOT a state a poke reaches: `+ska-poke` called with the root sock `%void` (the gate passes `&+sub.ovo`):')
    if root:
        print('  the root bell it returns has a void sock: %s' % root.group(1))
    for nam, stage, vals in rows:
        if nam == 'vroot':
            print(line(nam, stage, vals) + '  %-10s %-4d' % ('%d(%d,%d)' % vals['guard'], vals['pop']))


if __name__ == '__main__':
    if len(sys.argv) > 3 and sys.argv[1] == '--lib':
        lib(sys.argv[2], sys.argv[3])
    elif len(sys.argv) > 2 and sys.argv[1] == '--driver':
        import regcorpus as RC
        names = list(CORPUS)
        if '--cases' in sys.argv:
            c = sys.argv[sys.argv.index('--cases') + 1]
            names = c.split(',') if c else []
        out = RC.driver(names)
        assert out.endswith(RC.DRIVER_TAIL)
        open(sys.argv[2], 'w').write(out[:-len(RC.DRIVER_TAIL)] + VOID + TAIL)
    elif len(sys.argv) > 2 and sys.argv[1] == '--sum':
        summ(sys.argv[2])
    else:
        raise SystemExit(__doc__)
