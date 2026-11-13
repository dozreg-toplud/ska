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
