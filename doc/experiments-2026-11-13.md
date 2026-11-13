# u3nc against u3n: parsers and the compiler, 2026-11-13

## 1. Results

The work of this day aimed at making compiled Nock (u3nc) faster than the bytecode interpreter (u3n) on Hoon parsers and on the Hoon compiler. Three benchmarks were used throughout, each run by the test harness in both interpreters with the products compared: `nuck:so` on twenty thousand atom literals read from a file, `ream` on the text of hoon.hoon (448 KB), and `mint:ut` of the parsed hoon.hoon against `%noun`. The times below are the minimum over several steady state runs, pinned to one core of a Ryzen 9950X, in a ReleaseFast build without LTO.

```
                     start of the day         end of the day
                     u3n       u3nc           u3n       u3nc      ratio
nuck (20k literals)  530 ms    182 ms         544 ms    132 ms    4.13
ream hoon.hoon       1005 ms   1415 ms        1026 ms   332 ms    3.09
mint hoon.hoon       9886 ms   3845 ms        9839 ms   2985 ms   3.30
```

The ratios at the start of the day were 2.91, 0.71 and 2.57. The parser was slower compiled than interpreted in the morning and is three times faster in the evening. The two parser benchmarks vary by about 3% between builds of the interpreter that execute the same number of instructions, which is attributed to the placement of its opcode functions, so differences of that size between rows of this document are not meaningful. Four changes account for the difference, in the order of their size: a change of six lines in `+stir` of hoon.hoon (section 3), a cache for the entry programs of indirect calls (section 4), a binary search in place of the linear chain of a `?-` (section 9), and a lower limit on the registers a fork splits a noun into (section 13). The first run of each benchmark, which includes the analysis and the compilation, did not change materially (3.9 s, 36 s and 44 s).

## 2. Tooling

Every experiment on the library used to need a ship, because the steel pill (the compiled SKA core) and the ivory pill (the kernel of the test harness) were made by generators in a pier. Both are now made by the harness itself. The steel pill is hoon.hoon and the library compiled from source by the kernel that the harness has already booted, and the ivory pill is hoon, arvo, lull, zuse and three libraries compiled the same way, so the harness evaluates the body of the respective generator in u3n and writes the jam.

```
U3NC_STEEL_GEN=out.pill U3NC_STEEL_SYS=desk/sys/hoon.hoon \
  U3NC_STEEL_LIB=desk/lib/nock-compilation.hoon nock-compile-test    # 14 s
U3NC_IVORY_GEN=out.pill U3NC_IVORY_SRC=<dir of the seven sources> \
  nock-compile-test                                                  # 23 s
U3NC_STEEL=out.pill U3NC_IVORY=out.pill nock-compile-test            # use them
```

Both outputs were compared with the committed `steel.c` and `ivory.c` and are byte-identical to them, which validates the procedure. A change of the library is therefore type-checked with `hc` in a fifth of a second (the checker needs a scratch desk with `sys.kelvin` and without a `sys/` directory, which `~/work/ska-scratch/x/hc.sh` provides), built into a pill in 14 seconds, and tested. The probe mode of the harness also takes the source of its gate from a file (`U3NC_PROBE=@file`) and the sample from another (`U3NC_PROBE_FILE`), which is how the parser benchmarks receive input that the analysis cannot treat as a constant. The script `~/work/ska-scratch/x/bench2.sh nuck|ream|mint` produces one line of the table above.

## 3. The default sample of the fold in +stir

The largest single effect of the day is a property of the standard library that the jets of u3n hide. `+stir`, which `+star`, `+plus`, `+most` and `+more` are built on, first collects the results of its rule in a list and then folds that list with `+roll`. The gate given to `+roll` declares its sample with `$_`, the mold whose default value is the example itself.

```hoon
%+  roll  lef
|=  _[vex=(fel tub) wag=wag]  :: q.vex is always (some)
^+  wag
:-  (last p.vex p.wag)
[~ (raq p.u.+.q.vex p.u.q.wag) q.u.q.wag]
```

Building this gate evaluates `[vex=(fel tub) wag=wag]` to obtain the default sample, i.e. it runs the rule `fel` once more on the original input of the `+stir`, and discards the product, because `+roll` replaces the sample at each step. In u3n the `%fun` jet of `+stir` replaces the whole body, so the extra run never happens there. In u3nc the body runs as compiled Hoon, the rule cannot be proven free of crashes and effects, and so it runs. A `+stir` nested in the first element of another `+stir` is doubled again, therefore the cost compounds with the depth of the grammar. Writing the fold as a loop removes the gate and with it the extra run.

```hoon
|-  ^+  wag
?~  lef  wag
=/  vex  i.lef                    :: q.vex is always (some)
%=  $
  lef  t.lef
  wag  :-  (last p.vex p.wag)
       [~ (raq p.u.+.q.vex p.u.q.wag) q.u.q.wag]
==
```

With this kernel `ream` of hoon.hoon takes 365 ms in u3nc instead of 1050 ms, while u3n stays at 1020 ms. The counters of the compiled run show the same thing as work not done, with direct calls going from 20.0 million to 6.3 million, indirect calls from 362 thousand to 113 thousand, and allocated cells from 23.4 million to 8.3 million. A search of hoon, arvo, lull and zuse found no other gate whose default sample evaluates a call of this kind. The change is committed on the local branch `dozreg/ska-stir` of the urbit repository, the desk's own `sys/hoon.hoon` follows it, and both pills were regenerated from it.

## 4. Indirect calls and their entry programs

An indirect call is a Nock 2 whose formula the analysis could not determine, compiled to the `NOK` op, which looks the entry program of the formula and the subject up at run time. A counter per calling program showed that every indirect call of the Hoon parser comes from one place, the dispatch `(q.n.hel tub)` of `+stew`, because `+stew` builds its table as a treap ordered by `+mor`, a hash comparison that the analysis does not compute, so the rule taken from the table is unknown code. Each such call cost about 4000 cycles, 21% of the run. The lookup scanned every entry of the formula, nine on average since many rules share the formula of a combinator's inner gate, and for each entry it built a key cell, hashed it and fetched from the memo cache the last subject that had matched that entry.

The lookup now starts with one fetch from the transient memo cache of the road, keyed by the formula and the context of the subject, the context being the tail of the tail, which is what a gate keeps when only its sample changes. The value is the entry that a subject with this context matched last, together with that subject, and the new subject is checked against the entry's sock only where it is not the same noun as the remembered one, which for a rule called again is three or four nodes. The scan remains as the path taken on a miss. An indirect call costs about 500 cycles after the change, 34 thousand entries are scanned per parse instead of 3.2 million, and `ream` on the stock kernel went from 1.41 s to 1.10 s. The per-entry cache of last subjects (`u3d_match_las`) is replaced by this one.

## 5. Why +ev did not fold the Hoon parser

`+ev` was the fuelled interpreter that ran a direct call during the analysis on the known part of its subject and replaced the call by its product. It was allowed to read only code, i.e. parts of the subject inside the template of a registered core or the battery of a core that the run had called, so that a fold would never pin the input of the root into a bell. The post-mortem ran the last commits that had it (ska `3bbfae4`, vere `a0981789bd`) with the failure counters of the C jet extended. The verdict is that generality fails first and scale second.

```
ream of hoon.hoon, +ev as it was           folds 11,892 of 38,438 tries
  indirect calls per parse                  362,630  (the same with +ev off)
  fuel 200k -> 2M -> 50M                    folds, tries and indirect calls unchanged
  tries rooted at an arm of vast/norm/sail  3 folds, 189 failures
```

Every rule closure of `vast` carries the `vast` core as its context, and that core has the payload `[bug wer]`, a sample, which the code test never accepts, so the final realization of the product fails for each of them regardless of fuel. A minimal pair confirmed it, the same small grammar folding completely as a plain core (no indirect call left, 84 ms against 157 ms) and not at all as a door with that sample, and it also showed that an unregistered core that is merely carried is refused without any sample. The same pair shows that `+stew` is not an inherent source of indirect calls, because its dispatch becomes direct once its table is known. When the code test was relaxed by a heuristic so that the door became readable, small rules folded entirely (`rope:vast` went from 24,000 indirect calls to none), but the trap of `wide` takes 115 thousand steps and was folded again for each of 107 subject socks, and the analysis of `ream` did not finish its first poke in half an hour. `nuck` itself never folded completely, because its table is built inside `|= a=nail`, so its closures carry the input.

## 6. A two-pass analysis, prototype

The restriction to code existed because the first analysis runs on a subject that is entirely known, the root's input included, so nothing but a rule about code keeps the evaluator from the input. The prototype on `dozreg/x-p2` removes the reason for the restriction instead of relaxing it. The analysis runs twice. The first pass is the present one and serves only to find what of the subject the root uses as code. The second pass starts from that code alone, therefore everything it knows about any subject was computed from the root's code and from constants in it, which makes it static, and the evaluator may read all of it. A second extension lets a run that ends in a noun not entirely known (a closure that carries the dynamic sample of an enclosing gate) produce what is known of that noun and the provenance of the rest, so that the call stays in the code while the analysis sees through its product.

On `nuck` with literal input the second pass folds 1055 of 1929 tries and leaves no indirect call, in fact it folds the whole parse. On input read from the sample the analysis did not finish in forty minutes. The causes named by the post-mortem apply here too and are engineering rather than design. The memoization of a try is keyed by the whole subject sock, so the same trap is run again from every context, where a key made of the formula and of the parts actually read would share it. Each realization of a value walks it and unions the cape of what was read, which made one try of 630 thousand steps take 18 seconds. The equality test realizes both operands whole where knowing that one is a cell would settle a `?~`. A prototype that addresses these three points is the natural next step if the direction is wanted, and the recursive descent numbers of section 7 give its ceiling.

## 7. Recursive descent against combinators

The JSON parser of zuse was copied without its jet hints and compared with a first-order rewrite of the same grammar, which has no rule values, threads the tape and returns small tuples, and gives equal products on a 2.7 MB document and on 6365 malformed and valid cases.

```
JSON, 2.7 MB                                u3n        u3nc
jet de:json:html                             32 ms      32 ms
combinators, as in zuse                    5073 ms    2238 ms
combinators, +stir folding in a loop       5576 ms     944 ms
recursive descent, same string handling    1708 ms     220 ms
recursive descent, ASCII fast path          759 ms     115 ms
nuck subset: kernel combinators            2539 ms     722 ms
nuck subset: recursive descent              757 ms      54 ms
```

Recursive descent is therefore three to four times faster than combinators in u3n and four to ten times faster in u3nc on like-for-like work. The combinator JSON parser executes no indirect call at all in u3nc, so the gap is not dispatch. The counters attribute it to the closures themselves, with 137 million argument moves and 128 million head and tail fetches for 32 million direct calls in the loop version, i.e. each call unpacks the environment of its rule into registers. This is the cost that static resolution of the closures (section 6) or a rewrite of a parser would remove, and it bounds what either can give.

## 8. A +stir jet for u3nc

Since the stock `+stir` is slow only where its Hoon runs, the alternative of running the jet in u3nc was measured. No row of the driver table can attach to `+stir` today, because the analysis compiles each instance specialized on its rule, the code of the rule being part of the bell, and `+cole-match` gives a ring only to a bell that nests in the registered template. The match was therefore forced in a scratch copy of the library, and three drivers were tried on the kernel with the loop `+stir`.

```
ream of hoon.hoon, u3n 1020 ms
compiled Hoon +stir, specialized on its rule          371 ms
C driver, entry looked up at each slam                539 ms
C driver, the rule's entry resolved once per call     439 ms
C driver, n-ary program with split arguments          about 395 ms, estimated
stock jet, the rule slammed in u3n                   1253 ms
```

One parse makes 118 thousand calls of `+stir`, 427 thousand slams of the rule and 309 thousand slams of the fold gate. The lookup costs about 200 ns per slam, and resolving the entry once leaves about 92 ns per slam for consing the core and running the entry program of the whole subject. Calling the n-ary program with split arguments would save about 50 ns more by the measurements of the earlier `+turn` experiment, which lands near parity and not ahead, since the compiled loop already calls the rule directly and has the fold gate of `+star` inlined as a cons. A site of this kind remains worth having for gates that are data to the analysis, as with `+turn`, and not for combinators whose rules it knows.

## 9. The compiler

The profile of `mint` in u3nc had one family of ops at 22% of the time, `EQI`, the comparison of a register with a constant followed by a branch. A `?-` over a head-tagged union compiles to one test per case, and each test was three ops, a cell test, a fetch of the head and the comparison, so `+open:ap` with its eighty cases ran up to 240 dispatches to select one. The comparison was also slow by itself, because a tag of four characters does not fit the two-byte operand width and the variable width was decoded a byte at a time.

```
B_i:  CLQ s @B_i+1          ::  is the subject a cell
      HED s -> t            ::  its head, again
      EQI_V %tag t! @B_i+1  ::  compare, 11 bytes
      <the case>
```

Two changes address this. The variable-width operand is read as one word and masked, which took `mint` from 3.85 s to 3.57 s. A new last pass of the optimizer, `+switch-chains`, recognizes a chain of four or more such tests of one register against direct atoms and rebuilds it as the cell test and the fetch once, followed by a binary search over the sorted constants with a new branch `%lti` (less than an immediate, `LTI` in the bytecode) and one final comparison, the blocks of the chain being reused as the nodes of the tree. That took `mint` to 3.38 s on the stock kernel, and the comparison ops went from 22% to about 7% of the profile. A third change removes the variable width from these ops altogether. An atom of more than two bytes is no longer an immediate of `IMM`, `EQI` or `LTI` but a literal, loaded by `IML` and compared by `EQL`, which now decides a comparison with a direct atom without a call, so the ops on tags use the one-byte encoding and need no second dispatch. With the loop `+stir` kernel `mint` went from 3208 ms to 3002 ms by this change.

What remains is spread out. Cell allocation and release are about 17% of the time (96 million cells per run against 337 million in u3n), mugs about 7%, and the interpreter runs 4.4 times fewer instructions than u3n at a lower rate, 2.7 per cycle against 4.0, with 164 million mispredicted branches per run, which is the dispatch and amounts to roughly 15 to 19% of the time. The function that allocates most is `fond:ut` with its inner loop, 30 million cells per run, returning nested units and tagged pairs that the callers take apart at once. Only about a third of all cells die by being taken apart while uniquely owned, so returning such values in registers is estimated at under ten percent for the compiler, and it requires a convention for sums (a tag and registers), not for fixed tuples.

## 10. Baking

The guard in `+pick` that fell back to the code bell when the subject computed at a site did not provide the callee's code never fires. It was counted over the test suite including the core compiling itself, over `ream` and over `mint`, and the count is zero, which agrees with the construction, since the caller's bell holds what the callee's code requirement comes from and `+know` recomputes the rest as the analysis did. It is now an assertion.

The same method applied to the fixed point of `+bake-graph` found the claim of its comment to be false. The comment says that every change shrinks a bake, and the counters say that a bake grew 218 times during `ream` and 8 times during `mint`, while the cutoff after sixteen evaluations, which exists to end what does not settle, never fired. The cause is the meet of what the sites know, taken with `+msg-sock`, which returns nothing known wherever either cape is an atom, also where both socks know the same noun, so its result depends on the order of the sites and on the shape of their capes. The meet is now the intersection, `+purr:so`, with the bake brought to a normal form so that one knowledge is one noun. With it no bake grows, the change is asserted, and the counter is removed. The intersection had to memoize its descent, without which the bakes of `nuck` took 5.6 s instead of 1.2 s. The compiled programs run as fast as before, and there are fewer of them (510 to 460 on `nuck`, with 236 literals becoming 89).

A larger simplification is implied by section 6. If the analysis itself ran on static knowledge only, the subject of every identity would already be what its callers statically know, and a bake would be the meet of the identities that share a code bell, computed by grouping, without `+know`, the worklist or the variants. The heuristics that widen the code requirement so that `+know` sees whole kernels (`+core-chains`, `+core-atoms`, the battery rule) exist for the same reason and would go with it. This is a design direction and not something done.

## 11. What did not pay

An inliner over the IR, on `dozreg/x-inline`, replaces a call of a small function that does not call itself by its blocks, so that the alias pass can cancel cells across the former boundary. It gives 4 to 5% on the parsers and nothing measurable on the compiler, for a first run that is 24% slower. The cells of a callee do not cancel when its returns merge, as the two shapes of a parser's `edge` do, so the pass would need the continuation duplicated per return before it pays.

A pass that turned a borrowing head or tail fetch into an uncounted alias when its product is only read and dropped was written, passed its tests and was removed. Of the 172 million such fetches in one `mint` only 7.8 million produce an indirect noun, the rest being direct atoms, mostly tags, whose reference counting is already one skipped branch.

## 12. Caches

The fill-source counters of the processor, which say where each refill of the data cache came from, were read in steady state on one core.

```
                 cycles   from L2   from L3   from DRAM   page walks
mint u3n  1 run   48.9G    172M      15.1M      90k         1.8M
mint u3nc 5 runs  89.2G    470M      76.6M      309k        8.5M
ream u3n  20 runs 105G     470M      3.8M       252k        0.4M
ream u3nc 40 runs 74.3G    610M      27.2M      353k        0.9M
```

Almost nothing is filled from DRAM, at most 0.2% of the time, and the refills from L2 and L3 together are about a tenth of the time of `mint` in u3nc. These workloads fit the 32 MB of L3 of one chip half, so a processor with a larger L3 would not run them faster, and what limits the interpreter is the predictability of its dispatch more than the locality of its data. A ship with a loom of several gigabytes may behave differently and can be measured with the same counters.

## 13. The registers a fork splits a noun into

When only one branch of a fork takes a noun apart, the compiler hoists the split to the entry of the function unless it would make more than `+split-max` registers, in which case the noun is passed whole and the branch that reads it splits its one register. The limit was 32. A parser passes the rules it does not select down a chain of forks, e.g. the nodes of a `+stew` table or the alternatives of a `+pose`, so with a high limit every function of the chain takes the parts of all the rules still ahead as arguments and moves them at each call. The limit was swept on the three benchmarks, each run alone on a pinned core.

```
split-max    mint       ream      nuck
32           3052 ms    380 ms    161 ms
12           2976 ms    358 ms    151 ms
6            3061 ms    334 ms    133 ms
4            3314 ms    335 ms    134 ms
```

The parsers gain steadily as the limit goes down and the compiler is indifferent until 4, where it loses 8%, which is attributed to loops that then fetch on every iteration what they kept in registers before. The limit is 6 now. The two workloads pull in opposite directions because the limit does not distinguish a noun that is forwarded once from one that a loop reads repeatedly, and a rule that made that distinction would serve both better than any single number.

## 14. Reading what the caller made of constants

The two-pass prototype of section 6 is superseded by a rule that needs no second pass, on the branch `dozreg/x-prov`. The evaluator receives the provenance, in the caller's subject, of the subject of the call it tries. A part that is known and has no provenance was built by the caller from constants of its own code, so it cannot be the input of the root and reading it pins nothing, therefore the evaluator may read it. The claim rests on an invariant of the analysis that was checked case by case, namely that every producer of a known value without provenance is a literal, a cons of such values, the product of a callee with that property, or a fold that read only code and such values. Two further extensions were needed. A run may end in a product that is known in part, which the call keeps as a value, and the test of a list for emptiness does not read the list when the caller consed it over a constant, since such a noun is a cell in every run.

```
                    u3n        u3nc, main lib   u3nc, with the rule   indirect calls
nuck                541 ms     132 ms           90 ms                 18k -> 0
rope:vast           206 ms     48.5 ms          34.5 ms               -> 0
synthetic, 16x6     315 us     107 us           87 us                 -> 0
synthetic, 16x12    610 us     222 us           201 us                -> 0
```

With the rule the dispatch of `+stew` is direct in `nuck:so`, in every synthetic grammar written in the style of `vast` (a door with a sample, traps under `%memo.%core`, `+knee` recursion), and in the arms of `vast` that were tried, where `rood`, `gash` and `rump` end with no indirect call and `scat`, `long` and `wyde` with a handful. The gain in running time is between 10% and 35% over the main library, which is the size expected from section 7, the closures still being unpacked at each call. The cost is the first run. The analysis of `nuck` takes 11.5 s instead of 3.4 s, an arm of `vast` that reaches `wide` takes three to six minutes, and `ream` as a whole did not finish in forty minutes.

The cost was located with synthetic grammars, which `desk/gen-syn/gen.py` generates for a number of rules and a number of alternatives per table, so that a case that shows the behaviour runs in tens of seconds. The time is mildly superlinear in the number of rules and strongly superlinear in the width of the tables, 11.5 s, 36 s and 179 s for 6, 12 and 24 alternatives with 16 rules, and it is spent in the analysis proper, which runs each of the 910 functions of the middle case 2.8 times at 16 ms a run, and not in the evaluator. For `vast` the profile is dominated by the release of memory under deep structural comparisons of map keys. The evaluator's own repetition was measured and reduced. Of the fresh runs on `wide:vast` 90% gave a product that an earlier run had given, because its memoization is keyed by the whole subject, and a memo that records what a run asked of its subject and replays the questions on a new subject halves the fresh runs. Memoizing the cons of socks, tried as the same idea one level down, changed nothing measurable.

## 15. State and open points

Everything is on local branches and nothing is pushed. In vere, `dozreg/nc-x` (worktree `~/work/ska-scratch/wt/vere-x`) has the harness, the entry cache, the `LTI` op and the regenerated pills. In the ska repository, `dozreg/x-static` has the baking changes, `+switch-chains`, the limit of section 13, the desk's hoon.hoon and this document, `dozreg/x-inline` the inliner, `dozreg/x-p2` the two-pass prototype and `dozreg/x-prov` the rule of section 14. In urbit, `dozreg/ska-stir` has the change of `+stir`. The full suite passes on the combination with reference counts checked after every run (279 checks).

Three decisions are open. The first is whether the rule of section 14 is worth the work on the cost of the analysis, for which the evidence is a gain of 10 to 35% on parsers now, a ceiling of four to ten times from section 7 that also requires the closures to stop being unpacked, and a first run that does not yet scale to `vast`. The second is whether returns in registers for sums are worth their convention given an estimate under ten percent on the compiler, with the parsers gaining more only after their closures are resolved. The third is the smaller engineering left in the interpreter, of which jump threading for the inliner is the visible item.

## 16. Products returned in parts

A function of the compiler's output returned one noun in one register, so a callee that ended in a cons allocated a cell that its caller, more often than not, took apart again. The experiment gives a function a return shape, i.e. a tree whose leaves are registers and whose inner nodes are pairs that are never made, and lets a direct caller receive the leaves. The shape of a function is found before the function is compiled, per strongly connected component of the call graph, as the meet over the returning paths of the form of the product on each path, where a form says at each position whether the product is a pair the function makes there (a cons, an edit, the product of a callee that itself returns in parts), a pair that exists already, a constant, or an opaque noun. In the interpreter the first leaf travels as the product did, and the others go through a small array that the callee fills with `RTS` ops before its return (`DOX`) and the caller empties with `RTL` ops right after the call, which leaves the register allocator untouched. Where the caller takes one noun, which is the case for C, for a memoized call and for a function entered with its whole subject, `DOX` conses the leaves by the shape it carries, therefore a shaped function can be called from anywhere.

```
|=  b=@  ^-  [@ @]
?:  =(b 0)  [1 2]
=/  r  $(b (dec b))
[+.r (add -.r +.r)]

before                         after
 0: BRZ  0!f @8                 0: BRZ  0!f @15
 3: IML  #0 -> 0                3: IMM  2 -> 0
 6: DON  0                      6: IMM  1 -> 1
 8: DEC  0! -> 0                9: RTS  #1 0!
11: CAL  #0                    12: DOX  #0 1
13: CEL  0                     15: DEC  0! -> 1
15: HED  0 -> 1                18: CAL  #0
18: TAR  0! -> 0               20: RTL  #1 -> 0
21: ADD  1! 0 -> 1             23: ADD  1! 0 -> 1
25: COR  0! 1! -> 1            27: RTS  #1 1!
29: DON  1                     30: DOX  #0 0
```

On the left the recursive call returns a cell, which the caller checks, fetches from twice and reuses for its own cons, and on the right both halves arrive in registers, so that twenty activations allocate no cell where they allocated twenty. The shape of this function is a pair of two leaves because both returning paths make a pair, the constant `[1 2]` counting as one whose halves are immediates. The base case therefore loads two immediates in place of one literal, which is the price a constant pays for the agreement of all the paths.

Three rules for the forms were measured, and they differ in what they accept on a path that does not make the pair. Under the first rule a path had to make it, and no function of the parsers qualified, because a rule of the parser returns on failure the edge it received from its callee, `?~ q.vex vex ...`, and that edge comes from a jet or from an indirect call. Under the second rule a noun that the function had fetched into, and that is therefore known to be a cell, counted as well, and the parser of hoon.hoon then allocated a fifth more cells, since functions that only pass a pair through split it and their callers consed it again. The third rule, which is the one kept, requires the pair to be made on one returning path at least and to be known to be a cell on the others.

```
                    main           third rule
nuck                136-141 ms     128-131 ms
ream of hoon.hoon   342-347 ms     334-336 ms
mint of hoon.hoon   3112-3266 ms   3065-3158 ms
ream: cells consed  5.99 M         5.05 M
ream: of them new   3.67 M         3.62 M
ream: fetches       40.3 M         36.0 M
```

The gain is six percent on `+nuck`, three on `+ream` and about two on `+mint`, measured side by side on a loaded machine, and the counters explain why it is not more. The conses that disappeared were mostly ones the interpreter already made in place, in the cell of a noun the same function had just taken apart (section 9), so the number of cells actually allocated hardly moved, and the time went down only by the fetches and drops saved less the `RTS` and `RTL` ops added. No further optimization followed from the shapes by themselves, i.e. there was no cascade, and three reasons can be named. Firstly, the product of a parser rule is a pair whose second half is a unit, which is a sum and not a product, and the unit and the pair under it are still consed and taken apart on every call. Secondly, the jets at the leaves of a parser hand over their edges as nouns. Thirdly, a branch on a returned noun is compiled before the callee's paths are known, so a caller cannot yet jump straight from the callee's path that made a `~` to its own code for `~`.

A version that would cascade is therefore a larger design than this one, and its parts can be listed in the order they depend on each other. A sum needs a tag register and the registers of its cell case, the callee filling them per returning path, which the compiler can do since each path has its own return block. The caller then needs its test of the tag joined with the test the source code performs on the noun, which is jump threading over the blocks of the intermediate code, the same pass the inliner of section 11 was found to need. Finally the conversion between a noun and its parts has to be avoided at jets, which means array drivers that return parts. The work is on `dozreg/x-rets` in the ska repository and `dozreg/nc-rets` in vere, and the full suite passes on the pair.

## 17. What `hc` does not do

`hc` is a compiler for Hoon written in C, and on `(ride %noun hoon.hoon)` it takes 357 ms where u3nc takes 3.51 s and u3n 11.2 s, with the same type and the same formula produced by all three. The comparison was made by an agent that instrumented copies of both programs, and its files are in `~/work/ska-scratch/hc-cmp`. `hc` is not an interpreter of the Hoon compiler but a direct port of `+ut` and of the parser to C, in which a noun is a 32 bit handle, every cell is interned in one table at the moment it is consed, nothing is freed while a file is compiled, and the results of `+fond` are C structures instead of nested units.

```
                  hc        u3nc      u3n
parse             7.0 ms    334 ms    1026 ms
mint              343 ms    3041 ms   9867 ms
mint: cells       13.1 M consed, 1.8 M new   96.0 M allocated
mint: mugs        0.44 M    12.0 M
mint: equality    by handle 8.4 M walks, 28.7 M pairs
```

The largest single difference is not in the kind of work but in a limit. The transient memoization cache of the runtime holds 50,000 entries, `+mint` of hoon.hoon makes 575,649 saves, and 86% of them are evicted and computed again. With a limit of a million entries (`U3NC_HAP` in the harness, the `hap` option of the runtime) u3nc takes 2.46 s in place of 3.2 s and u3n 8.3 s in place of 10.3 s, for about 56 MB more memory, a figure I measured again on the frozen binary after the agent reported it. With that limit the number of bodies of `+nest`'s `+dext` that actually run becomes equal to the number in `hc`, which suggests that the two compilers then perform the same recursion.

The remaining factor of about seven divides into three terms, which overlap since equality and hashing happen mostly inside memo lookups. The interpretation of the arms themselves takes about 1300 ms against 195 ms for the corresponding C. The allocation, counting and freeing of 80 to 96 million cells takes 480 to 660 ms against 63 ms for 13 million interned cells that are never freed, and the surplus of cells comes from `+fond` returning nested units and tagged pairs, from sets used as loop guards, and from the tuples that key the memo tables. The lookups keyed by nouns take about 370 ns each, since a type rebuilt by `+fuse`, `+crop` or `+repo` is a new noun that must be hashed and then compared in depth with its equal in the table, against about 10 ns for a lookup keyed by handles. Hash-consing by itself is close to neutral at the present volume of allocation, since interning costs `hc` 18% of its own time, about 4.7 ns per cons, which is what the equality and the hashing it removes cost here.

## 18. A recursive descent parser for wide Hoon

Section 7 compared the two styles on JSON and on a subset of `+nuck`, and the comparison was repeated on a slice of the Hoon parser itself. An agent wrote a first-order parser for the wide forms, 74 arms and 1519 lines in `~/work/ska-scratch/rdh/rdw.core.hoon`, in which every arm takes a tape and returns the product with the rest of the tape, or an atom for failure. It accepts 99.6% of the 25,413 wide expressions harvested from hoon.hoon, zuse, arvo and lull that `wide:vast` accepts, declines the rest explicitly, and produces the same syntax tree on every one it accepts, in both interpreters.

```
              u3n        u3nc      u3nc over u3n
wide:vast     1576 ms    493 ms    3.2
RD            235 ms     30 ms     7.8
RD faster by  6.7        16.4
```

The recursive descent parser is 6.7 times faster under u3n and 16.4 times faster under u3nc, therefore u3nc gains more from the style, as it did in section 7. The counters give the reason per expression, which is 467 direct calls against 34, 326 cells against 38, 2501 fetches against 108 and 2206 arguments moved against 44, with 19 memo lookups and 8 indirect calls that the recursive descent parser does not have at all. One qualification is that `wide:vast` maintains a position and the farthest point of failure on every step, which `+rush` then discards, and the recursive descent parser computes neither.

## 19. The memo of `+nuck` and calls of new closures

The same agent found that the benchmark of `+nuck` used since section 1 measures a special case. `+nuck` is a gate whose body builds its dispatch table inside a trap under a memo hint, and the key of that hint is the trap's core, which contains the gate's sample, i.e. the text and the position being parsed. The benchmark's input has 20 distinct lines among 19,999, each parsed at the same position, so every call after the first twenty finds its entry.

```
++  nuck
  ~/  %nuck  |=  a=nail  %.  a
  %+  knee  *coin  |.  ~>  %memo.%core
  %-  stew
  ...

                           u3n       u3nc
same positions             527 ms    129 ms
distinct positions         641 ms    396 ms
distinct, gate removed     518 ms    121 ms
ream of hoon.hoon          1032 ms   341 ms
ream, gate removed         1010 ms   321 ms
```

When the positions differ the memo misses on every call, the table of `+stew` is built again, and the gate that `+stew` produces is a new noun. The call of that gate is indirect, and an indirect call must establish that its subject fits the program it is about to run. The program for this gate was compiled when the whole table was known, so its sock (the part of the subject it relies on as code) reaches into every rule of the table, and fitting a newly built table means a walk over 3782 nodes of that sock and 240 comparisons of subtrees in depth, about 60,000 cycles against about 400 for a table seen before. u3n pays nothing of the kind, and that is why the ratio falls from 4.1 to 1.6. The change measured in the last rows removes the second line of the arm, i.e. the gate around the trap together with its jet hint, for which the runtime has no driver. `+nuck` is then the gate that `+knee` produces, the core that keys the memo no longer contains the text, the memo hits on every call, and the table stays the same noun. `+ream` of hoon.hoon gains 6% under u3nc from it and 2% under u3n. The change is one line of hoon.hoon and is the user's to accept, like the one of section 3. Independently of it, about half of the 60,000 cycles is spent in the cache of section 4, which hashes the new closure and compares it with its equal before the walk that would have sufficed, and which could be skipped for a context that was never seen.

## 20. Where u3nc was slower than u3n

An agent measured every case it could construct in both interpreters, 934 rows in all, made of the tests of the suite, the cases of the jet table at a thousand items and 221 probes written for the purpose, each run once as an event of its own and once in a loop inside one road. Before its fixes u3nc was slower than u3n by more than 5% in 50 rows and one probe ran out of memory, and after them 11 rows remain, which belong to three causes that are described at the end of this section. Five causes were fixed, three in vere and two in the library, and each is stated here with the measurement that identified it.

```
                                       u3n       u3nc before   u3nc after
mule and mole, 1600 other entries      8 us      184 us        7.1 us
.*(a fol), 1000 calls                  83 us     102 us        47 us
a gate slammed from C                  53 ns     72 ns         30 ns
sort by a comparator from +snag        283 us    3848 us       299 us
hmac:hmac                              4.0 us    7.8 us        2.8 us
sort of 1000 atoms by +lth             248 us    432 us        244 us
```

The first cause was that the lookup of an entry program scanned every entry of its formula on a road whose cache was cold, and every gate slammed from C and every trap of `+mule` enters with the same formula, `[9 2 0 1]`, so the scan grew with the number of gates ever compiled. Entries are now filed by the head of their subject. The second was the key of the cache of section 4, a cell that was built, hashed and compared on every indirect call, which is now a direct atom made of two mugs. The third was in the library, where an indirect call of a jetted gate ran the Hoon of the arm, and the entry is now one jump through the ring. The fourth is the template restriction of section 8 itself, which the agent lifted only for rings that have a driver, since lifting it for all rings stops the baking of specialized combinators and costs `+nuck` 4%. The fifth is a driver that runs the C sort when the comparator has a live jet.

Three causes remain. A `+roll` whose gate is data pays for a lookup at every element where the jet of u3n resolves the gate once, and it was 2.3 times slower. A table outside the loom, keyed by the nouns of the formula and of the context and valid for one departure from the home road, brings it to 1.5 times (33.2 against 22.5 microseconds per thousand), and the user chose to keep that table and not to write into programs, since a program on the home road is never on the road of the call in steady state. The same table does nothing for `+ream`, because 60% of its indirect calls have contexts that were consed during the parse. A `run:by` with a trivial gate is 7 to 27% slower, 40 ns per node against 34 for the C walk, and reverses as soon as the gate does work. A single memo hit that is the whole computation costs 161 ns against 114, because the key of u3nc is rebuilt from the argument registers, four cells that are hashed and compared, where u3n hashes a subject whose mug is cached.

## 21. Explicit caches in `+ut`

The branch `dozreg/hoon-memo` of the user replaces the memo jets of the compiler by caches in the compiler's own state, threaded through a door inside `+ut`, with the same eight arms cached and the same granularity. Each cached value carries the tests it depends on, so the caches are correct with respect to the set of holds in progress without help from the runtime. The agent of section 17 measured it on `+mint` of hoon.hoon with the commit applied to the present kernel, the memo jets having nothing to attach to since the hints are gone.

```
mint of hoon.hoon          u3n       u3nc
memo jets, 1M entries      7.8 s     2.3 s
explicit caches            13.1 s    4.3 to 4.5 s
u3r_mug calls              13.7 M with jets, 141.9 M explicit
u3r_sing calls             6.9 M, 50.7 M
cells allocated            76.5 M, 120.3 M
```

The explicit scheme is 1.7 times slower under u3n and 1.9 times under u3nc, and the compiler does the same amount of compiling in both schemes, the bodies run per arm being equal within a few percent, with `+nest` running fewer under the finer rule of the branch. The difference is the container. The caches are `by` maps, which are treaps ordered by mug, the one of `+nest` holds about 327 thousand entries, and a lookup therefore walks some thirty nodes and their keys, about 1.1 microseconds against a quarter of that for a memo jet. A fast path for mugs that are already cached changed nothing, which suggests that the cost is the memory traffic of the walk and not the arithmetic. The hypothesis that u3nc would gain more from ordinary compiled code than from jets called by subject was half right, since the threaded code costs u3nc 0.2 s where it costs u3n 3.9 s, but the maps are the same C in both and dominate. The fixes that the diagnosis suggested were then tried in turn, at the user's request.

```
mint of hoon.hoon                          u3nc      u3n
memo jets                                  2.33 s    7.8 s
explicit caches, as on the branch          4.42 s    13.5 s
transferring put:by and put:in             4.31 s    13.2 s
the cache taken out of the state first     4.09 s    13.1 s
a trie on the bits of the mug, with jets   3.57 s    12.6 s
uni:in by cutting                          3.05 s    11.9 s
the facade's mint under ~+                 2.85 s    11.6 s
```

Each row adds to the one above, and the products are the same at every step. A driver that takes ownership of the map edits the nodes on the path in place where the root and each node below it are referenced once on the current road, and copies from the first shared node on. In the kernel as written only 17% of the puts arrived with such a root, because the compiled code borrows the cache while the state still holds it, and taking the cache out of the state before the put brings that to 74%. The container that paid is a binary trie on the bits of the key's mug, in which no key is compared on the way down, and it pays only with jets. With the caches cheap, the union of the sets of tests became the largest allocator, 39.6 of 106 million cells, and a union that returns every subtree it does not change as itself, which is the same noun since a treap has one shape per set, removes nine tenths of that. Memoizing the facade's call lets the runtime drop the caches with the road. The explicit scheme is then 1.23 times the memo jets under u3nc and 1.47 times under u3n, where the remainder is the interpretation of the threaded code. Four fifths of the puts still meet a node with a second holder below the root, which was located to the state tuple and not found. The work is on `agent/nc-memo-fast` in vere and `agent/hoon-memo-fast` in urbit, and the union and the put drivers are separable from the rest.

## 22. The recursive descent parser for whole files

The parser of section 18 was extended to tall form and whole files and placed in the base desk as one library, `pkg/arvo/lib/rd-vast.hoon` on the branch `dozreg/rd-parser` of the urbit repository, 3467 lines. It offers `+ream`, `+rain` and `+vice` with the interfaces of the stock arms, runs the recursive descent parser first, and calls the stock parser where that parser declines the input or finds no parse, so that a syntax error is reported by the stock parser and the library is correct on every input.

```
ream        stock u3n   stock u3nc   library u3n   library u3nc
hoon.hoon   995 ms      320 ms       184 ms        32.7 ms
zuse.hoon   454 ms      144 ms       87 ms         15.6 ms
lull.hoon   250 ms      81 ms        62 ms         11.1 ms
arvo.hoon   116 ms      41 ms        21 ms         3.7 ms
```

The four kernel files give syntax trees identical to those of the stock `+ream` in both interpreters, and on hoon.hoon the library is 5.4 times faster under u3n and 9.8 times under u3nc. The whole-file path is slower per byte than the wide slice because it splits lines, checks for comments at every character and carries the line state, which the agent did not break down further. Debug spots are a mode, as they are in `+vast`, and cost 22 to 28% when on. In a second round the library was taught sail, block cords and block tapes, `#/`, and the forms that continue past the end of a line, so that it now declines nothing that the stock parser accepts in the base desk, `sys/vane/eyre.hoon` included, which it parses in 18.7 ms under u3nc against 95.3 ms. It still calls `nuck:so` and its relatives for the rare syntaxes of atoms and `cram:vast` for markdown under a tag. It never accepted what the stock parser rejects, in 26,128 wide candidates, 85,419 mutated lines and 7,107 mutated files.

## 23. Drivers for the parser combinators

The question of section 8 was asked again for every combinator that has a jet in u3n. An agent forced the match of the template for a list of labels, wrote array drivers for thirteen combinators, and measured them on `+ream` of hoon.hoon with four ways of calling a rule back from C.

```
all thirteen drivers                                      ream     against 322 ms
the rule's entry looked up at each slam                   477 ms   +49%
the n-ary program the compiled combinator would call,
  resolved once per site                                  262 ms   -18%
the same, a callee's own driver called directly           238 ms   -25%, with a fault
```

The answer depends on the callback and not on the combinator. With a lookup at each slam every driver but those of `+stew` and `+sfix` loses, `+plug` by 91%, as `+stir` did in section 8. When the site hands the driver the n-ary program of the function that the compiled instance would have called there, all thirteen together gain 18%, since the closures are no longer unpacked into registers at every level, and the counters show it as 2.54 million direct calls for 7.29, 9.1 million arguments moved for 36.4 and 12.9 million fetches for 40.7, paid with 12.5 million cells for 7.9 because the rules now exist as nouns. `+stew` gains 8 to 9% under every mechanism, its rule being data to the analysis in any case. This contradicts the expectation that section 8 suggested, which was drawn from a combinator that loops in C.

The gain requires the instance to stay specialized in the analysis, so that the library knows the function each callback would call and can put it in the site. Of the ways to let a ring attach, a bell that may know more than the template and a template with holes at the axes of the rules both keep that knowledge, and compiling the instance unspecialized loses it and gives the first row of the table. The costs elsewhere are that a ringed function is excluded from baking, that the first run is 35 to 50% longer, and that one callback of `+glue` never resolves. The fastest variant bails once in the second run of the probe, for a reason that was not found, and only `+ream` was measured.

## 24. The cost of the analysis under the rule of section 14

Section 14 ended with an analysis that did not finish on `+ream` of hoon.hoon. An agent found the superlinear term in the test for homeomorphic embedding in `+recursive-call`, which walked every new callee against every function in progress with the same formula, and replaced most of those walks by a comparison of two 4096 bit signatures, which rejects soundly. Half of the time on the arms of `+vast` was not in the call graph at all but in baking, where `+know` evaluated the same part-known values repeatedly, and those products are now kept.

```
first run            before               after, lib only   with new jets in vere
synthetic 16x24      160 s                14 s              14 s
wyde:vast            388 s                205 s             106 s
ream of hoon.hoon    none in 40 minutes   376 to 405 s      218 s
```

The analysis now finishes, and the steady state it produces is worse than that of the main library, 557 ms for `+ream` against 350 ms measured the same day. It leaves 71 thousand indirect calls per parse, fewer than the 113 thousand of the main library but costing 13 thousand cycles each, a third of the run, because their contexts are new nouns matched against large socks. The largest caller is a loop of `+stew` compiled with an unknown table. The embedding test fires on that loop when an outer table holds, by value, the table of a loop already in progress, and the generalization that follows forgets the table, so the test that keeps the analysis of `+vast` at minutes is also what leaves its dispatch generic. Lifting the threshold or the fuel did not finish within twenty minutes or exhausted an 8 GB loom, and runs with an hour and 16 GB were started at the user's request. The smaller parsers keep the gains of section 14.

## 25. Inlining

Section 16 left the parsers with a product that is consed again at every `;~`, because the edge is passed as an argument into an instance of `+plug` or `+pose`. Those instances are small, not recursive and specialized per site, so a direct call of such a function was replaced by its code on the subject the call made for it, `[%2 p q info]` becoming `[%7 p n]`, before the function is compiled. The needs of the inlined code then reach the caller's registers and no interface is crossed.

```
ream of hoon.hoon      no inlining   48 nodes   128 nodes
direct calls           7.29 M        4.01 M     2.43 M
arguments moved        34.6 M        18.8 M     12.8 M
programs               2816          2010       1313
time                   317 ms        312 ms     349 ms
```

Inlining functions of up to 48 nodes removes 45% of the direct calls and gains 2% on `+ream` and 3.5% on `+nuck`, and a limit of 128 nodes makes `+ream` 11% slower. A profile at 128 nodes shows the calls 27 ms cheaper and the fetches, branches, hops, moves and drops 62 ms dearer. The cause can be assumed to be that an inlined callee which ends in a branch leaves its caller testing again what the callee has just decided, through the conditional that the lazy needs materialize, where a call would have returned the answer in a register. The transformation that would remove the second test, i.e. continuing each returning path of the callee into the matching path of the caller, was not built. Nothing is inlined into a function of its whole subject, since a `%mean` trap is deferred in the n-ary functions only. The limit is 48 in the library, at a cost of about 5% of the first run.

## 26. Sums in registers

The reasons of section 16 pointed at sums, so a product that is an atom on some returning paths and a pair made on others was given a shape as well. It is returned as a tag register followed by the registers of the halves, and the tag is the atom itself when the product is an atom and any cell when it is a pair. Every test that the caller performs on the product, for a cell or against an atom, is therefore the same test performed on the tag, and the compiler only has to know which registers are read by tests alone.

```
|=  b=@  ^-  (unit @)
?:  =(b 0)  ~
?:  =(b 1)  `7
=/  r  $(b (dec b))
?~  r  ~
`+(u.r)

30: DEC  0! -> 0
33: CAL  #0
35: RTL  #1 -> 2
38: BRZ  0!f @49
41: DRO  2
43: RTS  #1 1
46: DOX  #0 1
49: DRO  1
51: CEL  0!
53: INC  2! -> 1
56: IML  #1 -> 2
59: RTS  #1 1!
62: DOX  #0 2
```

The excerpt is the recursive step of the function. The call returns the tag in slot 0 and the payload in slot 2, the test of `?~` is a `BRZ` on the tag, the path for `~` returns the tag and a zero, and the path for a unit checks the tag to be a cell where the source fetches `u.r`, increments the payload, and returns a literal cell as the new tag. No cell is allocated in twenty activations where twenty were. The head of the unit takes no register, since every path agrees that it is `~`.

```
                               sums off    sums on
RD parser, wide slice          30.0 ms     30.5 ms
  cells consed                 940 k       566 k
  fetches                      2.64 M      1.85 M
RD parser, ream of hoon.hoon   35.1 ms     35.8 ms
nuck                           117 ms      136 ms
  cells allocated              1.92 M      2.73 M
```

The measurement is negative. On the recursive descent parser, whose arms return an atom or a pair and whose callers test and take the result apart at once, 40% of the conses and 30% of the fetches disappear and the time does not move. On the combinator parsers the time goes up by 15%, because the edge is passed on as an argument, the sum is consed at each such call, and those conses are no longer the free ones made in a cell that was just taken apart. The feature is in the library, switched off, and the full suite passes with it on.

Read together with sections 16 and 25, the result suggests that in a threaded interpreter the unit of cost is the op. Returning a pair or a sum in registers trades a cons and two fetches for moves between registers, drops of the registers that a path does not use and a branch on the tag, about one op for one, and an allocation that reuses a cell was already cheap. These transformations remove work that native code would do in registers for nothing, which is not the case here, and the gains that were measured, 2 to 6% for products, came from fetches and drops and not from allocation.

## 27. A parameter that lost its definition

The work of sections 25 and 26 met a fault of the compiler that it did not introduce. `+sect` passes through the join of a Nock 6 every register that a lazy block past the join reads by proxy, as an argument of the block that ends the branch in which the proxy was made, and as an argument that passes nothing, `~`, on the other branch. The parameter of the join then stands for the register past the join, and an outer join passes that parameter further out in the same way. The convention is sound, since the parameter is read only on the paths through the branch that made it, and the interpreter defines a parameter that got nothing as 0.

```
block 0wml:  [%imm 1 0vaf]
             [%hop [[~ 0vgl] [~ 0vgk] [~ 0vgj] [~ 0vaf] ~ ~] 0wc2]

++  remove-hops
  ...
  ops     ?~(i.args-a ops [[%mov u.i.args-a i.args-b] ops])
```

The block is the end of a branch as `+alias` received it, and the registers `0vgl`, `0vgk` and `0vgj` occur nowhere else in the function. They were the parameters of an inner join. One predecessor of that join had been removed when `+alias` folded a branch on a known condition, and `+remove-hops` then merged the join into the predecessor that was left, turning each argument into a move, as the excerpt shows. For an argument that passes nothing it emitted no op, so the parameter lost its only definition, while the outer join still passed it along, and `+alias` failed when it looked the argument up. Had it not looked, the interpreter would have moved a slot that nothing had written. The fault therefore needs a lazy need across a join, which debug hints produce through their bonds, a condition that the optimizer can fold, and the surviving edge to be the one that passed nothing. The library's own code, compiled with `!:` and full of constant flags, met all three in `+form-of`, in the harness mode where the library compiles itself, and the kernel benchmarks, compiled without spots, never did.

The line and the convention of arguments that pass nothing entered the library together in 645bd00 of 2026-09-10, so the fault was present throughout. A probe that runs the `+poke` of the library held in one pill as the workload of the compiler in another (`~/work/ska-scratch/rets/bis/p-selfc.hoon`, 30 s) showed that the user's master 7cca243, `dozreg/x-static` and the earlier snapshots of this work all fail on the same code. The fix makes the parameter 0 on such an edge, which is what the interpreter does.

```
  ops     ?~  i.args-a  [[%imm 0 i.args-b] ops]
          [[%mov u.i.args-a i.args-b] ops]
```

With the fix the master compiles the failing code and the products of the probe agree with u3n, the failing source compiles itself, and a failure seen earlier on `+ream` at an inlining limit of 400 is gone as well. The full suite passes on the master with the fix (279 checks) and on the main line (282), and the steady state is unchanged. The fix is one commit on `dozreg/fix-remove-hops`, a branch from 7cca243, and is also on the main line.

The same round of testing showed that an assertion introduced in section 10 was wrong. That section replaced a guard in the baking pass, which skipped a call site whose sock did not contain the callee's own requirement, by an assertion, on the argument that the caller's bell always holds what the callee's requirement comes from. In `cram:vast` a caller computes a gate in its body and then slams it. The analysis has the code of that gate from the computation that made it, whereas `+know`, which evaluates the caller again under its bake and the stored products of its callees, finds the gate unknown, so the sock of the site is short of the callee's requirement and the assertion failed the poke. The guard is restored on both branches, and such a site now picks no variant and takes part in the callee's bake like any other. The master never had the assertion. Whether the analysis is entitled to knowledge that `+know` cannot reproduce from the bells and the stored products is a question about the analysis that this work did not answer.

A second fault of the same family was resolved earlier. Where a constant or an atom met a lazy need for the parts of a cell, `+mede` and `+collapse-lazy-atom` replaced the lazy block by a crash, and a later fork of the same lazy need then failed in `+insert-hop`, which expects a hop. The need now crashes inside the block (`+crash-need`, a cell check on the atom followed by definitions that nothing reads), so the block keeps its place in the control flow.

## 28. State after the second half

The main line is now `dozreg/nc-rets` in vere and `dozreg/x-rets` in the ska repository, which contain the branches of section 15, the returns in parts of section 16, the fixes of section 20 with the table for indirect calls, inlining at 48 nodes and sums switched off. The kernel is `dozreg/ska-stir` in urbit with the loop `+stir` and `+nuck` without its gate, both accepted by the user, and the transient memo cache holds a million entries by default. The full suite passes on the combination with its embedded pills, 282 checks with reference counts.

```
u3n / u3nc, machine shared with agents
nuck                522 / 115 ms
ream of hoon.hoon   938 / 309 ms
mint of hoon.hoon   7.8 / 2.36 s
first run of mint   56 s, against 47.5 s before sections 20, 25 and 26
```

The first run of `+mint` is 8 s longer than before the merge, of which about 3 s is inlining and about 3 s the analysis of shapes, the rest not being attributed. The side branches are `dozreg/rd-parser` in urbit (section 22), `dozreg/nc-combjets` and `dozreg/x-combjets` (section 23), `dozreg/nc-cost` and `dozreg/x-prov-cost` (section 24), and the work on explicit caches of section 21, which is in progress. The open decision is whether the combinator drivers are worth the protocol of section 23, given that the recursive descent parser removes the combinators from the path of `+ream` altogether.
