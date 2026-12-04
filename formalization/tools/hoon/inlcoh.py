#!/usr/bin/env python3
"""inlcoh.py (track N3, 2026-12-04; LEDGER 10 row 7): is every entry of `inl.cache` what `+inlined`
computes for its key at the state it sits in (`InlCoh` of `lemmas/Compiler/CompInlinedL3.lean`, the
conjunct "every entry is `inl`'s" of `RInl`), and is the gate's answer on a miss the model's (the
converse of `InlGateSt.inlM`)?

  inlcoh.py IN.hoon OUT.hoon [--walk-mod N] [--live-fast] [--live-put]
  RUNHOON_LIB=OUT.hoon runhoon.sh DRIVER.hoon 3000 > out.txt
  inlcoh.py --sum out.txt [out2.txt ..]

Writes an instrumented COPY of nock-compilation.hoon (IN may be the plain library or another
instrumented copy whose driver needs its prints).  Two arms are added beside `+inlined`:
  +n3-ref    the text of `+inlined` itself, not instrumented and without its jet hint: THE REFERENCE
  +n3-check  [long-ska jets-hot cache] -> [ok n same]: every entry [k v] of `inl.cache` has a code
             entry at `k` and `v` is the nomm `+n3-ref` returns for `k` on `long-ska`, `jets-hot`
             and the cache with `inl` EMPTIED (threaded over the keys, so a callee met twice is
             read from the reference's own memo); `n` the number of entries; `same`: `sccs.cache`
             is the same noun after the reference ran (every `+scc-of` of it hit).  A failing key
             prints [%n3bad why mug-of-key].
The checks (tag, then the product of `+n3-check` unless said):
  %n3s kind   at the START of every `+poke` (a reached state), `kind` the tag of the ovum
  %n3e        at the END of a `%full`, `%dire`, `%fast` poke, on the state it returns
  %n3j        at the end of a `%jets` poke, on the state it returns (not a poke `Reach` allows)
  %n3p        after each of the two `+scc-of` of `+poke`
  %n3m        at the entry of `+compiled-mono` and `+compiled-nary` (the drivers that copy the body
              of `%full` call these on their own state)
  %n3i        at the entry of `+compile-scc-in` (the cache every compile starts from)
  %n3c        after the `+scc-of` of `+callee-compiled`
  %n3w        after the `+scc-of` inside `+inlined` (mid-walk; with `--walk-mod N` only where the
              mug of the callee is 0 mod N)
  %n3r has eq same  at the return of `+inlined` on a MISS: `sccs.cache` held the bell at the call
              (`has`: the precondition `SccsHas SC0 b` of `inlKeep_closed`); the nomm it returns,
              which is the entry it stores at its bell, is `+n3-ref` of the bell at the cache it was
              called on with `inl` emptied (`eq`); `sccs.cache` is the noun it was called on
              (`same`).  A call with `has` false is counted apart ("off"): it is a driver's own call
              of `+inlined` on `*comp-cache`, where `eq` is still asked and `same` is not.
LIVENESS: `--live-fast`: the `%fast` poke keeps `inl.cache` when the rings change and the `%jets`
poke keeps the stale entries; `--live-put`: the gate stores the table nomm of its bell, not the
inlined one (the answer it returns is unchanged).  The checks must then fail.
"""
import sys, re, collections


def gen(inp, out, walk_mod, live_fast, live_put):
    src = open(inp).read()

    def rep(old, new, count=1):
        nonlocal src
        assert src.count(old) == count, (old, src.count(old))
        src = src.replace(old, new)

    # the reference: the text of +inlined as it is
    a = src.index('++  inlined\n')
    b = src.index('::\n++  compile-unary\n', a)
    ref = src[a:b]
    assert ref.count("  ~%  %inlined  ..ride  ~\n") == 1
    ref = ref.replace("  ~%  %inlined  ..ride  ~\n", "").replace('++  inlined\n', '++  n3-ref\n')
    check = """++  n3-check
  |=  $:  long-ska=_[=_code =_jets =_calls]:*long-ska
          jets-hot=jets-comp
          cache=comp-cache
      ==
  ^-  [ok=? n=@ud same=?]
  =/  ref=comp-cache  cache(inl ~)
  =/  l=(list [k=bell v=nomm])  ~(tap by inl.cache)
  =/  n=@ud  (lent l)
  |-  ^-  [? @ud ?]
  ?~  l  [& n =(sccs.ref sccs.cache)]
  ?.  (~(has by code.long-ska) k.i.l)
    ~&  [%n3bad %nocode `@ux`(mug k.i.l)]
    [| n |]
  =/  r  (n3-ref k.i.l long-ska jets-hot ref)
  ?.  =(-.r v.i.l)
    ~&  [%n3bad %differ `@ux`(mug k.i.l)]
    [| n |]
  $(l t.l, ref +.r)
"""
    src = src[:b] + '::\n' + ref + '::\n' + check + src[b:]

    # mid-walk, after the +scc-of inside +inlined (the first occurrence is +inlined, the second +n3-ref)
    site = "    =^  s=(set bell)  sccs.cache  (scc-of c calls.long-ska sccs.cache)\n"
    assert src.count(site) == 2
    if walk_mod > 1:
        ins = ("    ~?  =(0 (mod (mug c) %d))  [%%n3w (n3-check long-ska jets-hot cache)]\n" % walk_mod)
    else:
        ins = "    ~&  [%n3w (n3-check long-ska jets-hot cache)]\n"
    i = src.index(site)
    src = src[:i] + site + ins + src[i + len(site):]

    # the return of +inlined on a miss (first occurrence)
    site = "  =-  [new cache(inl (~(put by inl.cache) b new))]\n"
    assert src.count(site) == 2
    put = "(~(put by inl.cache) b new)"
    if live_put:
        put = "(~(put by inl.cache) b nomm:(~(got by code.long-ska) b))"
    new = ("  =/  n3-in  cache\n"
           "  =-  ~&  :*  %n3r\n"
           "              (~(has by sccs.n3-in) b)\n"
           "              =(new -:(n3-ref b long-ska jets-hot n3-in(inl ~)))\n"
           "              =(sccs.cache sccs.n3-in)\n"
           "          ==\n"
           "      [new cache(inl " + put + ")]\n")
    i = src.index(site)
    src = src[:i] + new + src[i + len(site):]

    rep("""    =^  new-scc=(set bell)  sccs.cache.gen
      (scc-of b-callee calls.long-ska sccs.cache.gen)
""", """    =^  new-scc=(set bell)  sccs.cache.gen
      (scc-of b-callee calls.long-ska sccs.cache.gen)
    ~&  [%n3c (n3-check long-ska jets-hot cache.gen)]
""")
    rep("""  ^-  [(map bell straight) cache=comp-cache]
  ?:  (levy ~(tap in scc) ~(has by nary.cache))
""", """  ^-  [(map bell straight) cache=comp-cache]
  ~&  [%n3i (n3-check long-ska jets-hot cache)]
  ?:  (levy ~(tap in scc) ~(has by nary.cache))
""")
    st = "(n3-check [code jets calls]:long-ska.state jets-hot.state cache.state)"
    rep("""  ^-  [straight _cache.state]
""", """  ^-  [straight _cache.state]
  ~&  [%n3m """ + st + """]
""", 2)
    rep("""      (scc-of func calls.long-ska.state sccs.cache.state)
""", """      (scc-of func calls.long-ska.state sccs.cache.state)
    ~&  [%n3p """ + st + """]
""")
    rep("""      (scc-of b.ovo calls.long-ska.state sccs.cache.state)
""", """      (scc-of b.ovo calls.long-ska.state sccs.cache.state)
    ~&  [%n3p """ + st + """]
""")
    rep("""  ?-    -.ovo
      %jets
""", """  ~&  [%n3s -.ovo """ + st + """]
  ?-    -.ovo
      %jets
""")
    rep("""    :_  ..poke
    [%ir func out new]
""", """    ~&  [%n3e """ + st + """]
    :_  ..poke
    [%ir func out new]
""")
    rep("""    [[%ir b.ovo out ~] ..poke]
""", """    ~&  [%n3e """ + st + """]
    [[%ir b.ovo out ~] ..poke]
""")
    rep("""    [~ ..poke]
""", """    ~&  [%n3e """ + st + """]
    [~ ..poke]
""")
    stale = "(~(rep in stale) |=([b=bell m=_inl.cache.state] (~(del by m) b)))"
    rep("      inl.cache.state\n        " + stale + "\n",
        "      inl.cache.state\n        " + ("inl.cache.state" if live_fast else stale) + "\n")
    rep("""    :-  [%drop ~(tap in stale)]
""", """    ~&  :-  %n3j
        %:  n3-check
          [code jets calls]:long-ska.state
          hot
          cache.state(inl """ + ("inl.cache.state" if live_fast else stale) + """)
        ==
    :-  [%drop ~(tap in stale)]
""")
    if live_fast:
        rep("    =?  inl.cache.state  !=(cole call.cole.jets.long-ska.state)  ~\n", "")
    open(out, 'w').write(src)


def summ(files):
    for f in files:
        cnt = collections.Counter()
        ent = collections.Counter()
        bad = collections.Counter()
        nbad = 0
        off = 0
        kinds = collections.Counter()
        for line in open(f, errors='replace'):
            line = line.strip()
            if line.startswith('[%n3bad'):
                nbad += 1
                continue
            m = re.match(r'\[%(n3[a-z]) (.*)\]$', line)
            if not m:
                continue
            tag, rest = m.group(1), [re.sub(r'^[a-z]+=', '', w) for w in m.group(2).split()]
            if tag == 'n3s':
                kinds[rest[0]] += 1
                rest = rest[1:]
            cnt[tag] += 1
            if tag == 'n3r':
                if rest[0] != '%.y':
                    off += 1
                    if rest[1] != '%.y':
                        bad[tag] += 1
                elif rest[1:] != ['%.y', '%.y']:
                    bad[tag] += 1
                continue
            ent[tag] += int(rest[1].replace('.', ''))
            if rest[0] != '%.y' or rest[2] != '%.y':
                bad[tag] += 1
        print(f)
        print('  tag    checks   entries  failed')
        for tag in ['n3s', 'n3e', 'n3j', 'n3p', 'n3m', 'n3i', 'n3c', 'n3w', 'n3r']:
            if cnt[tag]:
                e = '-' if tag == 'n3r' else str(ent[tag])
                print('  %%%s %8d %9s %7d' % (tag, cnt[tag], e, bad[tag]))
        print('  pokes by kind:', dict(kinds), ' [%n3bad ..] lines:', nbad, ' %n3r off (no sccs entry at the call):', off)
        print('  TOTAL checks %d, failed %d' % (sum(cnt.values()), sum(bad.values())))


if __name__ == '__main__':
    if sys.argv[1] == '--sum':
        summ(sys.argv[2:])
    else:
        wm = int(sys.argv[sys.argv.index('--walk-mod') + 1]) if '--walk-mod' in sys.argv else 1
        gen(sys.argv[1], sys.argv[2], wm, '--live-fast' in sys.argv, '--live-put' in sys.argv)
