import lemmas.Compiler.CompRunSoftChain
import lemmas.Compiler.CompRunHintKP
import lemmas.Compiler.CompRunSoftLift2
import lemmas.Ska.SccLoopSoft2
import lemmas.Compiler.CompKernSoft
import lemmas.Compiler.CompRunStCons
import lemmas.Ska.SoftRunRes
import lemmas.Compiler.CompSofValue
import lemmas.Compiler.CompRunStSix
import lemmas.Compiler.CompRunStFive
import lemmas.Compiler.CompRunStUnary
import lemmas.Compiler.CompRunStSixAll
import lemmas.Compiler.CompRunSoftMean
import lemmas.Compiler.CompRunStHintD
import lemmas.Compiler.CompRunStInd

/-! # THE TABLE (track K14, 2026-12-04): every case of the pill's n-ary `+run` against its link to `runLCS2`

Taken from the Hoon (`desk/lib/nock-compilation.hoon`, `+run` in `+comp`, the cases in the order
of the source) and from the Lean of this directory, not from reports.  "S link" is a lemma that
concludes `CompRunAtXTS (runLCS2 env snd msup) ..` (the pill's `$` of `+run` at a rest whose
`soft` is the noun of ANY model soft map gives the noun of the model's product, `Gen` and soft
map).  "T link" is the weaker shape `CompRunAtXT` (the rest has no soft key and the run adds
none), which reaches `runLCS2` only through a model equation `runLCS2 .. (ofGen g) = (R ..).map
embS` and `crxts_of_xtE` (`CompSccOfSoft.lean`), from an EMPTY soft map and for a run with no
soft event.  The n-ary mode is `mono` `|` (the rest predicate `XN`).  MISSING means: no lemma
of that shape exists.

| case of `+run`                                   | S link (`runLCS2`, any soft map)          | T link at `mono` `|` (no soft event) |
|--------------------------------------------------|-------------------------------------------|--------------------------------------|
| cons, `%done` / `%next` / `%pick`                | **`linkM_cons`** at `MS` (K24, `CompRunStCons.lean`: every goal with `GInv`, every soft map, BOTH sub-runs free to change the soft map; the model text `consM`, `runLCS2_cons`); in the induction `comp_run_softChain2` | `comp_run_dirTNG` |
| `%0`                                             | **`crxts_n0`** (K19; every goal, every soft map: the case reads no `soft.gen`, `comp_run_n0A` is the one proof at ANY rest, `comp_run_n0_nextS` is gone); in the induction `comp_run_softChain2` (which runs under `%done`) | `comp_run_dirTNG` |
| `%1`, `%done` / `%pick` / `%next` (`+mede`)       | **`crxts_n1`** (K19; every goal, every soft map: `%done` / `%pick` by `comp_run_n1A` at any rest, `%next` by `comp_medeS`, `+crash-need` asking at a soft block; asks only that no sure need of the goal looks at axis `0`); in the induction (under `%done`) | `comp_run_dirTNG` |
| `%2` indirect                                    | MISSING                                   | `comp_run_dirTNG` |
| `%2` direct, pure call dropped                   | `comp_run_softChain2` for the formula `[%0 1] [%1 f]` with no key (K31: **`comp_run_n2_softDrop`**, at any soft map; nothing of the soft call runs) | `comp_run_dirTNG` (`crd_dropRT`) |
| `%2` direct, no memo key (`callee-need`), `sof` false, `%done` and other goals | `comp_run_softChain2` for the formula `[%0 1] [%1 f]` (K34: **`comp_run_n2_softTailR`** at the model's own `sof`, any soft map: `=?  gen  sof` is not taken, `(~(has by soft.gen) call-block)` is answered by `crn_hasS` whatever the map says, `softArgS`); MISSING for another subject or formula | `comp_run_dirTNG` under `CallOkTNG` |
| `%2` direct, memo key an atom or a cell (`this+~`) | MISSING                                 | `comp_run_dirTNG` under `CallOkTNG` |
| `%2` direct through a ring (`rin`)               | `comp_run_softChain2` for the formula `[%0 1] [%1 f]` with no key, soft (K31) or not (K34); MISSING otherwise | `comp_run_dirTNG` (`CompRunDirectRingN.lean`) |
| `%2` direct, soft call, `%done` (`jump-op`, `soft-new %tail`, `soft-bond`) | `comp_run_softChain2` for the formula `[%0 1] [%1 f]` with no key only (`SoftCallOk`; K26: `+callee-need` may MISS and compile the callee, as it does at 11 of the corpus's 20; K31: THROUGH THE CALLEE'S RING, `CallNounMTG` with `RinAt`, the block `%jmf` and the entry of `+soft-new` holding the ring) | (a soft event) |
| `%2` direct, soft call, other goals (`+kerf`, `call-op`, `soft-new %call`) | **`comp_run_n2_softTailR`** on every goal where the call is not dropped (K27: step `7` is `crd_blk_nextS`, `+kerf` at any soft map by `comp_kerfS`, `+soft-new` of kind `%call`; the model block is `softBlkS`; K31: through the callee's ring, the op `%caf`), for the formula `[%0 1] [%1 f]` with no key; in the induction for any callee with its code entry (K31: the dropped call is the row above) | (a soft event) |
| `%3`, `%4` under `%done` / `%pick` (`+re`, `+emit`) | **`linkM_three`**, **`linkM_four`** at `MS` (K39, `CompRunStUnary.lean`: every soft map; the model texts `threeM`, `fourM` with `+collapse-lazy-atom` a parameter, `runLCS2_n3`, `runLCS2_n4` at every goal); in the induction `comp_run_softChain2` at `dn = true` | `comp_run_dirTNG` |
| `%4` under `%next` (`collapse-lazy-atom`)        | **`linkM_four`** at `MS` at EVERY goal (K40: the `%next` branch from `ClaAt` / `ClaRes`, at `MS` `linkS_cla` (`comp_claS`) and `claS_res`); in the induction `comp_run_softChain2` at either flag | `comp_run_dirTNG` |
| `%3` under `%next` (`none-equivalent`, `collapse-lazy-atom`, `forl`) | **`linkM_three`** at `MS` at EVERY goal (K41: `+none-equivalent` by `ne_all`, then `p` at the goal itself, or `ClaAt` / `ClaRes`, `+forl` and the `%clq` block; `threeM_next_*`); in the induction `comp_run_softChain2` at either flag | `comp_run_dirTNG` |
| `%5` under `%done` / `%pick` (`+re`, `+emit`)    | **`linkM_five`** at `MS` with the head `linkS_fiveHead` (K38, `CompRunStFive.lean`: every soft map, both sub-runs free to change it; the model text `fiveM`, `runLCS2_n5` at every goal); in the induction `comp_run_softChain2` at `dn = true` | `comp_run_dirTNG` |
| `%5` under `%next` (`collapse-lazy-atom`, `forl`) | **`linkM_five`** at `MS` with the head `linkS_fiveHead` at EVERY goal (K41: the head on `M`, `fiveHeadM` with `+collapse-lazy-atom` a parameter, **`linkM_fiveHead`** / `res_fiveHeadM` from `ClaAt` / `ClaRes`; at `MS` `fiveHeadS_eq`, `linkS_cla`, `claS_res`); in the induction `comp_run_softChain2` at either flag | `comp_run_dirTNG` |
| `%6` under `%done` / `%pick` (the simple form: two `%hop` blocks, `+past-fork`, `(lazy-big (soft-less lazy))`, `+lazy-shut`) | **`linkM_six`** at `MS` with the tail `linkS_sixTail` (K37, `CompRunStSix.lean`: every soft map, the three sub-runs free to change it; `+soft-less` and `+lazy-shut` at any answer of `soft.gen`: `sl_all`, `lazy_shut_gate`, `six_tail_gate`; the model text `sixM`, `runLCS2_n6`); in the induction `comp_run_softChain2` under `%done` (the branches at the class's `dn`, the test at `dn = false`) | `comp_run_dirTNG` |
| `%6` under `%next` (`+leap`, `whole`, `this-only`, `soft-fork`, `fork`, `sect`, `+kerf`) | **`linkS_sixNext`** (K42, `CompRunStSixAll.lean`: `linkM_sixNext` on `M : RunSt` at `MS`, the four branches with the recursion, `sixNextLCS_eq`; under `SoundAt` of the two branches, no `%10` at axis `0` in them, `+past-fork` over the test); in the induction `comp_run_softChain2` at the flag `false` (K43: the clause asks `SoundAt` of the branches, the rest is `noAx0_softChain`, `callCode_softChain`), in every region | `comp_run_dirTNG` |
| `%7`                                             | `comp_run_n7TS2` (every goal, the sub-runs may change the soft map); in the induction with the induction hypothesis for BOTH `q` and the subject `p` (K23) | `comp_run_dirTNG` |
| `%10`                                            | **`linkM_ten`** at `MS` (K24, `CompRunStCons.lean`: axis not `0`, every goal with `GInv`, every soft map, both sub-runs free to change the soft map; `tenM`, `runLCS2_n10`); in the induction `comp_run_softChain2` | `comp_run_dirTNG` |
| `%11` atom tag, not kept (`hint-static` no)      | **`crxts_n11s_drop`** (K14; every goal, every soft map, from the link of `q`); in the induction `comp_run_softChain2` | `partH_n11s`, now at either `mono` |
| `%11` atom tag, kept (`%hse` / `%hsp`)           | **`crxts_n11s_kept`** (K14; from `SoundAt` and the link of `q` at its `%next` goal, `q` free to change the soft map); NOT in the induction (no S link of a non-`SoftFree` `q` under `%next`) | `partH_n11s_kept`, now at either `mono` |
| `%11` cell tag, not kept, clue `safe-nomm`       | **`crxts_n11d_drop`** (K14); in the induction `comp_run_softChain2` | `partH_n11d_nd`, now at either `mono` |
| `%11` cell tag, not kept, clue not safe          | **`linkM_n11d_nd`** at `MS` (K43, `CompRunStHintD.lean`: on `M : RunSt` at one goal, from the link and result of `q` there and the part of the clue; over `comp_run_n11d_nd`, K14); in the induction `comp_run_softChain2` (K43: the clue a member at `dn = false`) | `partH_n11d_nd`, now at either `mono` |
| `%11` cell tag, kept (`%hde` / `%hdp`, `toke`)   | **`crxts_n11d_kept`** (K16: `comp_run_n11d_kept` at `MS`; K30: its premise `CdRest` from parts by `cdRest_of`, its `GRes` by `res_cdFrom`, both on `M : RunSt`); in the induction `comp_run_softChain2` (K30), `q` and the clue at `dn = false` | `partH_n11d_kept`, now at either `mono` |
| `%mean`, constant (`%hcp` / `%hce`)              | MISSING (`cm_*` still on `CompRunAtXT`)    | MISSING at `mono` `|` (`partH_mean_no` is at `&`; the pill takes the same branch at `|`) |
| `%mean`, deferred, `+sound` yes                  | MISSING                                   | MISSING (the model `runLCHR` at `mono` `|` is `none` there) |
| `%mean`, deferred, `+sound` no (`soft-new %mean` with `aux`, `soft-bond`) | MISSING (`comp_soft_new` holds at any `aux` and `comp_soft_bond` exists, the case that calls them does not) | (a soft event) |
| `%12` (`+kerf`, `%spy`)                          | MISSING (`+kerf` has no link at a non-empty soft map) | `partH_n12`, now at either `mono` |

State of the T column at `mono` `|` after K14: the tower `CompRunHint{Res,Leaf,Cons,Five,Ten,Six*}`
(written by `runhintr.py`) and the hint parts above are against `runLCHR env snd mo msup` with
`mo` a variable, one text for both values.  There is still no CLASS theorem at `mono` `|` with
hints: `comp_run_hintM` is at `XM`, and the direct call at `mono` `|` (`PartRTNR`,
`CompRunDirectRingN.lean`) is fixed at `runLCMR env false`, not yet at any `R`.

The helper arms under the S column, at ANY model soft map (state after track K15, 2026-12-04;
"link" is the pill's gate, cited by Hoon path, against the model's operation on `GenSf`):

| helper arm                         | link at any soft map                         | how it is stated once |
|------------------------------------|----------------------------------------------|-----------------------|
| `+has:by` on `soft.gen`            | **`crn_hasS`** (K15: any map, any block; it was "at the key just put") | generalized in place |
| `+soft-new`, every kind (`%call`, `%tail`, `%mean`) | `comp_soft_new` (it held at any `kin` and any map already; `snEntry_eq` gives the entry of kind `%call`) | as found |
| `+soft-bond`                       | `comp_soft_bond`                             | as found |
| `+soft-ask`                        | `sask_gate` (`CompSccLoopSoftCoerce.lean`: at a key of the map, or dropping; a missing key is `+jab:by`'s crash, never reached because `+kern` and `+crash-need` test `has` first) | as found |
| `+walk-lazy`                       | **`comp_walk_lazy_all`** (K15: any state type `σ` with its noun `N`, any walk that meets `WalkEqs`; `walkEqs_T`, `walkEqs_S`) | generalized in place |
| the gate of `+kern`                | **`kern_gate`**, **`kern_gate_all`** (K15: at any answer of `soft.gen`, `KernSoft`; the soft branch runs `+soft-ask`, arm `s6/comp/$/soft-ask`) | generalized in place; `KernSoft.out` is the old hypothesis, `kernSoft_S` the soft map |
| `+kern`                            | **`comp_kernS`** (`CompKernSoft.lean`, against `kernS`) | instance of `comp_kern_walk`, as is `comp_kern_all` |
| `+kerf`                            | **`comp_kerfS`** (`CompKernSoft.lean`, against `kerfS`) | instance of `comp_kerf_of`, as is `comp_kerf_all` |
| `+crash-need`                      | **`comp_crash_need`** (K15: at any answer of `soft.gen`, `KernSoft`; the soft branch is `+soft-ask`, for an immediate after `[%imm n r]`), **`comp_crashNeedS`** (`CompKernSoft.lean`, against `crashNeedS`) | generalized in place; the six callers pass `KernSoft.out` |
| `+mede`                            | **`comp_medeS`** (K19, `CompKernSoft.lean`, against `medeLS`, every lazy need with no look at axis `0`) | `md_loop`, `md_gate`, `comp_mede_walk` generalized in place to any `M : RunSt` with the model `cr` of `+crash-need` and its link under `Q`; `comp_mede_all` (`MT`) and `comp_medeS` (`MS`) are the instances; the generated copies `md_loopF`, `md_gateF`, `comp_mede_allF` are gone |
| `+collapse-lazy-atom`              | **`comp_claS`** (K40, `CompKernSoft.lean`, against `collapseLazyAtomLS`, every lazy need with no look at axis `0`): the arm over its walk `comp_cla_walk` (`CompClaGen.lean`) at the walk of the soft model, the gate `cla_gate_all` (K39) at `kernSoft_S` | `comp_collapse_lazy_atom_all` is the other instance of `comp_cla_walk` (statement unchanged) |
| `+soft-less`                       | **`sl_all`** at any answer `sf` of `soft.gen` (K37: generalized in place, `CompSixHelp.lean`; at `MS` the answer is `hhas_S`, from `crn_hasS`) | `sl_all` at `Lazy.noSoft` |
| `+soft-fork`                       | MISSING at a soft map                         | |
| `+lazy-shut`                       | **`lazy_shut_gate`** at any `sf` and any outcome of `+kern` (K37, `CompSixHelp.lean`), **`comp_lazy_shutS`** at a soft map (`CompRunStSix.lean`, with `comp_kernS`) | `comp_lazy_shut` (the instance at `x.NoSoft`) |

State after track K19 (2026-12-04).  Added to the S column: the leaves `%0` and `%1` at every goal
(`crxts_n0`, `crxts_n1`), both in the induction.  K15's correction holds: `%0`, and `%1` under
`%done` / `%pick`, read no `soft.gen`, so their old proofs now conclude `CompRunAny` (the link at
ANY rest; `CompRunAny.at` gives `CompRunAt`, `crxts_of_any` the soft shape); `%1` under `%next`
goes through `+mede` at `MS`.  The induction `comp_run_softChain2` is still stated under `%done`
only, and its `%7` case still takes the subject `p` through `crxts_softFree2` (`LeafQ`,
`MedeAllAt`).  NEXT, in the coordinator's order (track K20 counted the corpus: 20 of its 22 soft
one-bell compiles are one soft tail call under `%done` with cons, `%0`, `%1`, `%7` around it,
11 of them also `%10`; 2 are the soft call under another goal beneath a `%11` with a cell tag):
(1) cons and `%10` over sub-runs that change the soft map, on `M : RunSt` (K14's pattern), which
needs the induction over EVERY goal with the invariant of the goal (`GInv`, or what `crxts_n1`
asks: no look at axis `0`), and then `%7` with a general `p` in place of `crxts_softFree2`;
(2) `crxts_n11s_kept`, K16's `crxts_n11d_kept`, `crxts_mean_konst` into the induction; (3) the
soft call under the other goals (`comp_kerfS`, `comp_soft_new` of kind `%call`); (4) only then
`%3`, `%4`, `%5` (after `+collapse-lazy-atom`), `%6` under `%next` (`+soft-fork`, `+leap`, `+kerf`;
under `%done` it is in the class since K37) and the keyed forms of `%2`.

State after track K23 (2026-12-04).  The induction `comp_run_softChain2` is now over EVERY goal:
`SoftChainOk2` has a flag `dn` (`true`: the nomm runs under `%done` only; `false`: under any goal
with `GInv`), and the theorem gives, on every goal with `GInv gs.g goal` (only `%done` at
`dn = true`) and every soft map, the link `CompRunAtXTS (runLCS2 ..)` AND the result `GRes` of
the model's run.  The `%7` case takes the induction hypothesis for its subject `p` at `dn = false`
on the goal `q` returned (`GRes` of `q` gives its `GInv`): `crxts_softFree2`, `LeafQ`, `SoftFree`,
`MedeAllAt` and the per-`%7` result hypothesis are gone from the class and the theorem.  The old
`%done` statement is the instance at `goal := %done` (where `GInv` is `drop = false`).  Two facts
of the MODEL ALONE are asked by the class where it uses them, and are not proved: the result
`GRes` of the soft tail call under `%done` (at that call, as `SoftCallRes` of
`CompRunSoftRes.lean` asked its `GInv`), and `MedeKeepS k` at a `%1` that may run under `%next`
(`medeLS` at a soft map does not lower `re`, `bo` and keeps `drop` off; there is no `KM` class on
`CMS` yet, `BoUpS` of `Ska/CollapseRun.lean` gives `bo` only).

State after track K24 (2026-12-04).  Cons and `%10` are stated ONCE on `M : RunSt`
(`CompRunStCons.lean`: `linkM_cons`, `linkM_ten` against the model texts `consM`, `tenM`, whose
tail `consTailM` is shared, with the results `res_consM`, `res_tenM`), for parts given as `PartM`
(a run function with its link under `GInv`, its `GRes` and `+past`), and both are IN the induction:
`SoftChainOk2` has the clauses `cons p q` (both parts at `dn = false`) and `%10 a v q` (`a` not
`0`, both parts at `dn = false`); `+past` over a part is `pastL` by `pastAt_code`, because a member
at `dn = false` has no direct call (`callCode_softChain`).  `runLCS2_cons`, `runLCS2_n10` are the
model equations at `MS`.  The same two lemmas at the run state `MQ Q` give `comp_run_consLRTQ`,
`comp_run_n10LRTQ` (`CompRunSoftQ.lean`, no longer copies).  COUNT (`tools/hoon/softclass.py`,
tally `softclass.txt`): 20 of the corpus's 22 soft one-bell compiles have a nomm of the shape of
`SoftChainOk2 .. true ..`; the other 2 hold the soft call under `%next` beneath a kept `%11` with
the cell tag `%spot`.  For the 20 the class still asks, per compile: `SoftCallOk` at the call (the
nouns of the pill's tables), the `GRes` of the model's soft tail call, and `MedeKeepS k` at each
`%1` of a part (every one of the 20 has one); the last two are the model-only facts above.
NEXT: the kept hints into the class (`crxts_n11s_kept`, `crxts_n11d_kept`, `crxts_mean_konst`: a
clause and the `GRes` of the hint's text each), then the soft call under the other goals.

State after track K26 (2026-12-04).  EXECUTED (`tools/hoon/softcall.py`, tally `softcall.txt`): at
the soft call of each of the 20, every decidable conjunct of `SoftCallOk` holds except the
read-only `NeedRead`, false at 11 (the callee is missing in `nary.cache`: `+callee-compiled`
compiles its SCC inside the call).  So the soft tail link (`crd_callNTS`, `comp_run_n2_softNT`,
`comp_run_n2_softTail`, `comp_run_n2_softTailR`) now threads the rest through `+callee-need`
(`CallNounMT` from `x` to `x0`, as the direct call's `crd_head6MT`), `SoftCallOk` takes the rest
relation `Y` (default `Eq`: the old read-only form, `softCallOk_of_read`) and `SoftChainOk2` has the
parameter `Y`.  The class is tied to the one-bell statement in `CompSccOfSoftOneRunSoft.lean`:
`oneRunS_of_softChain` gives `OneRunS` at a callee whose nomm is in `SoftChainOk2 .. true ..` at
`E := EMDS ..`, `Y := ExtSE (EMDS ..)`.

State after track K27 (2026-12-04).  (1) The two model clauses are gone from `SoftChainOk2`: the
`GRes` of the soft call is `res_softTail2` (now on every goal) and `MedeKeepS k` is `medeKeepS_all`
(track S1, `Ska/SoftRunRes.lean`).  (2) The soft call `[%2 [%0 1] [%1 f]]` with no key is linked on
EVERY goal where it is not dropped: the chain `crd_from7NTS`, `crd_callNTS`, `callLS_soft_tailK`,
`comp_run_n2_softNT`, `comp_run_n2_softTail`, `comp_run_n2_softTailR`, `copyH_softTail` takes the
goal as a parameter (it was `%done`), the model of step `7` is `softBlkS` (`CompRunSoftCall.lean`)
and its pill link `crd_blkS` (`crd_blk_doneS`, and the new `crd_blk_nextS` in `CompRunSoftTail.lean`:
`+simple-next`, `+kerf` by `comp_kerfS`, the `%cal` block, `+soft-new` of kind `%call`).  The class
clause of the call is `SoftCallOk` and, when the nomm may run under a goal other than `%done`
(`dn = false`), `env.pure b = false ∧ env.cod b = some false`: an impure callee is never dropped,
and `+past` over a part that holds the call needs its code entry (`callCode_softChain`).  NOT done:
the dropped call at a soft map (`crd_dropRT` is on `RunAtRT` at any rest, so it is the tail
`callLS_tailK` and the head of `comp_run_n2_dropNT`), and the kept hints in the class
(`crxts_n11s_kept`, `crxts_n11d_kept`, `crxts_mean_konst`), so the COUNT stays 20 of 22: the 2
outside are stopped by the kept `%11` with the cell tag `%spot` alone (`softclass.txt`); the soft
call beneath it, under `%next`, is now of the shape of the class.

State after track K30 (2026-12-04).  EXECUTED first (`tools/hoon/softcall.py`, the print `%k30p`
before the test of the drop): at every soft call of the 22 the callee is NOT pure and no call is
dropped; at the 2 of `hs1` the goal is `%next` with a need that is not none-equivalent.  So the
clause K27 wrote (`env.pure b = false`) holds at 22 of 22 and the dropped soft call is not needed by
the corpus (it is still MISSING).  The kept `%11` with a cell tag is a clause of `SoftChainOk2`
(`hintDynamic tag = true`, `SoundAt ctx snd q`, `q` and the clue `h` members at `dn = false`) and a
case of the induction: the link is `crxts_n11d_kept` with `CdRest` from `cdRest_of`, the result is
`res_cdFrom`, both stated once on `M : RunSt` in `CompRunHintKP.lean` (`cd_steps` generalized in
place; `partH_n11d_kept` is the instance at `MT`).  COUNT: 22 of 22 (`softclass.txt`; `softCls` of
`Ska/SccLoopHintCheck.lean` with the shape `softForm true`).  NOT in the class: `%11` with a kept
atom tag (`crxts_n11s_kept` with `ck_steps`, same edit) and `%mean` with a constant
(`crxts_mean_konst` with `cm_steps`); none occurs at a soft one-bell compile of the corpus.
(Track K31 made that edit: `ck_steps` and `cm_steps` are on `M : RunSt`.  The two clauses of the
class are still to add.)

State after track K31 (2026-12-04, LEDGER 10.3 F7).  THE SOFT CALL TO A REGISTERED BELL.  The
record `SoftCallOk` asked `env.ring b = none` and `CallNounMT` (no `call.cole` entry), false where
the callee is a `~/` gate.  The Hoon reads `rin` (line 3977) BEFORE the test `sof` (line 4001);
`sof` does not read it (`b-sur` does, through `(biff rin ~(get by jets-hot))`, `~` with no hot
driver); the soft branch hands it to `jump-op` / `call-op` (`%jmf` / `%caf`) and to `+soft-new`,
and the model `callLS` has had it since track I3.  Now the whole soft tail link is through the
ring, IN PLACE: `softBlkS`, `softTailEntry`, `softGs1`, `SoftPre` take `rin`; `crd_blk_doneS`,
`crd_blk_nextS`, `crd_blkS`, `crd_from7NTS`, `crd_callNTS` are on the subject `crdS6mR` with
`unitNoun id rin` (`crd_head6MTG`); `callLS_soft_tailK`, `comp_run_n2_softNT`,
`comp_run_n2_softTail`, `comp_run_n2_softTailR` take `CallNounMTG .. (env.ring b)` and no
`env.ring b = none`; `SoftCallOk` asks `RinOkN (env.ring b)` and `CallNounMTG` (with `RinAt`), as
`CallOkTNG` does for the call that is not soft.  The old record is the instance
`softCallOk_of_noRing`; `softCallOk_of_step` gives the record at a ring from `NeedStep`, `SureNoun`
and `SofRetS` at the ring.  `res_softTail2` never read the ring.  A callee with a HOT driver stays
outside (`RinAt`).  EXECUTED (`tools/hoon/softcall.py --ring`, tally `softcallring.txt`): of I18's
22 calls with the soft test `&` to a registered bell, 3 are at `mono` `&` (`+compiled-mono`: no
`+soft-new`, inside `CallOkTG`) and 19 are soft calls; every conjunct of the record, and the clause
of `SoftChainOk2` beside it, holds at 19 of 19.
THE DROPPED SOFT CALL (K30's 7.2) is in the class: the clause beside `SoftCallOk` was
`dn = true ∨ (env.pure b = false ∧ env.cod b = some false)` and is `dn = true ∨ env.cod b = some
(env.pure b)`; the case of the induction splits on `crdDrop (env.pure b) goal` and the dropped
branch is `comp_run_n2_softDrop` (`CompRunSoftTail.lean`).  The test of the drop (line 3966)
stands before the read of `rin` and before `sof`, the formula `[%1 f]` is skipped and the subject
`[%0 1]` returns its goal, so the run reads no `soft.gen`: the link is `comp_run_n2_dropNTR` at the
plain model at any rest, with `hq` of `crd_nfRT` / `crd_dropRT` / `comp_run_n2_dropNTR` now asked
only when the formula runs (in place), and the model is `callLS_tailK` at the bunt need.  So
`crd_dropRT` was not restated on `RunSt`: no member of the class has a dropped call whose parts
change the soft map.  `softChain_form` (`CompSccOfSoftCall.lean`) still takes the impurity `hK`
(stronger than the clause needs: its type can be `env.cod c = some (env.pure c)`).

State after track K34 (2026-12-04).  THE DIRECT CALL THAT IS NOT SOFT, AT ANY SOFT MAP.  Executed
first (`tools/hoon/regsoft.py`, tally `regsoft.txt`, the corpus with registered cores): of the 22
one-bell compiles with a soft event 18 hold a direct call with `sof` `|` (1,486 such calls in the
480 one-bell compiles against 32 soft calls, 71 of them compiled at a soft map that is not empty),
and EVERY direct call there has the form `[%2 [%0 1] [%1 f] ..]`.  The Hoon of the two calls is one
text (lines 3963 to 4089): `=?  gen  sof  (soft-new ..)` and then `?:  (~(has by soft.gen)
call-block)  (soft-bond ..)`; the model `callLS` has had both tests since track I3.  So the soft
chain took `sof` as a parameter IN PLACE, with no second chain: `softBlkS`, `softGs1`, `SoftPre`
take `sof`; the new `softArgS` is the need handed on (`+soft-bond` at a soft block, the plain need
otherwise); `crd_blk_doneS`, `crd_blk_nextS`, `crd_blkS`, `crd_from7NTS`, `crd_callNTS` are on the
subject `crdS6mR (loob sof) ..`; `callLS_soft_tailK`, `comp_run_n2_softNT`, `comp_run_n2_softTail`,
`comp_run_n2_softTailR` lost the hypothesis `env.sof .. = true` and take `CallNounMTG .. (loob
(env.sof ..)) ..`; `SofRetS` takes the value; the record `SoftCallOk` lost its conjunct
`env.sof .. = true` and asks the pill's `sof` to be the model's.  The clause of `SoftChainOk2` is
unchanged as text, so a nomm with soft calls beside direct calls of that form is a member (each
call in a part with its code entry `env.cod b = some (env.pure b)`).  `sofRetS_test` gives the
last field of the record at either value from `sof_test` and `SofIsTest`.  `softForm`
(`Ska/SoftShape.lean`) still admits the call only where its flag is `true`: the SCC side reads
`sfBells n = []` off it (`softShape_sf`), which is false for a nomm with a call in a part.

State after track K38 (2026-12-05).  (1) THE CALL IN A PART.  `softForm` has the direct call
`[%2 [%0 1] [%1 f] [~ b ~]]` at either flag; `softShape_sf` gives `SfNoAx0` only and the callees on
the product path get their code entries from `softChain_bells` (any nomm); the `sup` of a call is
`SupOk` (no `%10` at axis `0`, code entries); `SoftCallStat` asks `SofIsTest` and no value of `sof`
(`softCallOk_mem`, `softCallOk_of_state` at either value, `sofRetS_test`).  So a nomm with a soft
call in a part, or a soft call beside a call with `sof` `|`, is in the class from static facts.
(2) THE FLAG `dn = true` IS "NOT UNDER `%next`" (`%done` or `%pick`): `comp_run_softChain2` gives the
link there on every goal that is not `%next`; the test of a `%6` is a member at `dn = true`
(`linkM_six` asks the result of the test at `%pick` goals only, `ResAt`), and the clause of the call
holds the code flag at either `dn` (`callCode_softChain` at either flag, for `+past-fork` over a
test that holds a call).  (3) `%5` UNDER `%done` / `%pick` is stated once on `M : RunSt`
(`CompRunStFive.lean`: `fiveM` with the head a parameter, `linkM_five`, `res_fiveM`, the tail
`linkM_fiveTail`; `runLCS2_n5` at EVERY goal with the head `fiveHeadS`) and is a clause at
`dn = true`.  NOT done: the head of `%5` under `%next` at a soft map (`+collapse-lazy-atom`), `%3`,
`%4`, `%6` under `%next`, `%mean` with a computed trap, the dropped cell-tag hint with an unsafe
clue as a clause. -/

/-! # The corpus's soft chains on the fixed soft model `runLCS2` (track K, README Gaps 19 (g), 21.20)

`comp_run_softChain` (`CompRunSoftChain.lean`) links the chains `[7 p1 .. [7 pk [2 [0 1] [1 f]
[~ b ~]]]]` against `runLCS`.  On track I's `runLCS2` the same chain is linked here when every
`%1` constant of each soft-free `pi` fits every node `+mede` walks at the soft map the run of the
rest left (`MedeAllAt`, so `+crash-need`'s `+soft-ask` is not asked there; the case where it is
asked needs the pill link of that branch, not done).

* `callLS_congr_q`: a direct call with a `safeFolFol` formula never runs `rq`;
* `runLCS2_softTail_eq`: on the soft tail call, `runLCS2` is `runLCS`;
* `crxts_congr`: the link depends on the model only at its state;
* `comp_run_n7TS2`: the `%7` link on `runLCS2` (the proof of `comp_run_n7TS`);
* `SoftChainOk2` (K23: with the flag `dn`, `%done` only or every goal; K24: cons and `%10`),
  `MedeKeepS`, `liftS_some`, `runLCS2_cons`, `runLCS2_n10`, `callCode_safe`, `callCode_softChain`;
* (K27) the soft call is a member under every goal (`comp_run_n2_softTailR` on the goal, `res_softTail2`);
* **`comp_run_softChain2`** (K23): the class on every goal with `GInv`, link `CompRunAtXTS
  (runLCS2 env snd msup)` and result `GRes`, `%7` with the induction hypothesis for its subject,
  cons and `%10` (K24) by `linkM_cons` / `linkM_ten` at `MS` with the induction hypotheses as `PartM`;
* (K14) `linkM_S`, `yOkM_S`: the soft shape as a run state of `CompRunSt.lean` (`MS` itself is
  in `CompKernSoft.lean` since K19);
* (K19) `crxts_of_any`, **`crxts_n0`**, **`crxts_n1`**: the leaves at every goal and soft map;
  **`crxts_n11s_drop`**, **`crxts_n11s_kept`**, **`crxts_n11d_drop`**: three hint cases on
  `runLCS2`, each the instance at `MS` of the lemma that also gives the `CompRunAtXT` case. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-! ## The soft shape as a run state (`CompRunSt.lean`), and the hint cases on `runLCS2` -/

theorem linkM_S {R : Nomm → CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {gs : GenSf (TreapMap mugF)} :
    LinkM MS R ctx X Y n goal region gs ↔ CompRunAtXTS R ctx X Y n goal region gs := Iff.rfl

theorem yOkM_S {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkS X Y) : YOkM MS X Y :=
  ⟨h.refl, h.trans, h.pres, fun _ _ _ => rfl, fun _ hy => h.softY _ hy, fun _ hX => h.softX _ hX⟩

/-- **`%11` with an atom tag that is not `hint-static`, on `runLCS2`**, every goal, every soft
map: the link of `q` (`comp_run_n11s_ns` at `MS`). -/
theorem crxts_n11s_drop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm)
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {tag : Nat} (hs : hintStatic tag = false)
    (q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hq : CompRunAtXTS (runLCS2 env snd msup) ctx X Y q goal region gs) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11s tag q body) goal region gs :=
  comp_run_n11s_ns MS hs q body goal region gs (by simp only [runLCS2, hs, Bool.not_false, if_true]) hq

/-- **`%11` with a kept atom tag (`%bout`, `%xray`: `%hse` / `%hsp`) on `runLCS2`**, every goal,
every soft map, the run of `q` free to change the soft map: from `SoundAt` of `q` and the link of
`q` at the goal it gets (`comp_run_n11s_kept` at `MS`). -/
theorem crxts_n11s_kept (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x)
    {tag : Nat} (hst : hintStatic tag = true) (q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF)) (hs : SoundAt ctx snd q)
    (hq : ∀ nex0 g1 nex1 g2, simpleNextL goal gs.g = some (nex0, g1) → pastIfL snd nex0 q region g1 = some (nex1, g2) →
      CompRunAtXTS (runLCS2 env snd msup) ctx X Y q (CGoalL.next nex1.laz (jmp0 g2.bo)) region
        ⟨cfEmitG (ckEpil tag body nex1.th) g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11s tag q body) goal region gs :=
  comp_run_n11s_kept MS h7 snd hYr hst q body goal region gs
    (by simp only [runLCS2, hst, Bool.not_true, Bool.false_eq_true, if_false]; rfl) hs hq

/-- **`%11` with a cell tag that is not `hint-dynamic`, on `runLCS2`**, every goal, every soft
map, both sub-runs free to change the soft map: the link of `q`, and, when the clue `h` is not
`safe-nomm`, `+past` over `h`, the link of `h` and the `+copy` of its need
(`comp_run_n11d_nd` at `MS`). -/
theorem crxts_n11d_drop (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    {tag : Nat} (hdy : hintDynamic tag = false) (h q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF))
    (hq : CompRunAtXTS (runLCS2 env snd msup) ctx X Y q goal region gs)
    (hpa : safeNomm h = false → PastAt ctx env.cod h)
    (hh : safeNomm h = false → ∀ n1 (gs1 : GenSf (TreapMap mugF)) n2 g2,
      runLCS2 env snd msup q goal region gs = some (n1, gs1) → pastL env.cod n1 h region gs1.g = some (n2, g2) →
      CompRunAtXTS (runLCS2 env snd msup) ctx X Y h (CGoalL.next (Lazy.ofSure Sure.bunt) n2.th) region ⟨g2, gs1.soft⟩)
    (hcp : safeNomm h = false → ∀ n1 (gs1 : GenSf (TreapMap mugF)) n2 g2 n3 (gs3 : GenSf (TreapMap mugF)),
      runLCS2 env snd msup q goal region gs = some (n1, gs1) → pastL env.cod n1 h region gs1.g = some (n2, g2) →
      runLCS2 env snd msup h (CGoalL.next (Lazy.ofSure Sure.bunt) n2.th) region ⟨g2, gs1.soft⟩ = some (n3, gs3) →
      CopyH gs3.g.re n3.laz n2.laz) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11d tag h q body) goal region gs :=
  comp_run_n11d_nd MS h7 (yOkM_S hYk) hdy h q body goal region gs
    (by simp only [runLCS2, hdy, Bool.not_false, if_true]; rfl) hq hpa hh hcp

/-- **`%11` with a kept cell tag (`%spot`, `%slog`, ..: `%hde` / `%hdp`) on `runLCS2`**, every
goal, every soft map: from `SoundAt` of `q` and what the part from the run of `q` takes at `MS`
(`CdRest`: the links of `q` and `h` at the goals they get, the `CopyH` of the `+copy`). -/
theorem crxts_n11d_kept (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (msup : Option Nomm) {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    {tag : Nat} (hdy : hintDynamic tag = true) (h q : Nomm) (body : Noun) (goal : CGoalL CSet) (region : List Nat)
    (gs : GenSf (TreapMap mugF)) (hs : SoundAt ctx snd q)
    (hC : ∀ nex0 g1 nex1 g2, simpleNextL goal gs.g = some (nex0, g1) → pastIfL snd nex0 q region g1 = some (nex1, g2) →
      CdRest MS (runLCS2 env snd msup) ctx X Y q h tag body region nex1.laz g2.re g2.bo
        ⟨cdG4 tag body nex1.th g2, gs.soft⟩) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n11d tag h q body) goal region gs :=
  comp_run_n11d_kept MS h7 snd (yOkM_S hYk) hdy h q body goal region gs
    (by simp only [runLCS2, hdy, Bool.not_true, Bool.false_eq_true, if_false]; rfl) hs hC

/-- **`%0` on `runLCS2`**, every goal, every soft map (track K19): the case reads no `soft.gen`
(`comp_run_n0A`). -/
theorem crxts_n0 (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm)
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x) (ax : Nat)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hlok : ∀ laz th, goal = CGoalL.next laz th → WalkP lok0 0 laz) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n0 ax) goal region gs :=
  crxts_of_any hYr (by simp only [runLCS2]; rfl) (comp_run_n0A h7 ax goal region gs.g hlok)

/-- **`%1` on `runLCS2`**, every goal, every soft map (track K19).  Under `%done` / `%pick` the
case reads no `soft.gen` (`comp_run_n1A`); under `%next` it is `+mede` at any soft map
(`comp_medeS`: at a soft block `+crash-need` asks), where no sure need of the goal looks at axis
`0`. -/
theorem crxts_n1 (h7 : slot? 7 ctx = some compK) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm)
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYr : ∀ x, Y x x) (k : Noun)
    (goal : CGoalL CSet) (region : List Nat) (gs : GenSf (TreapMap mugF))
    (hlok : ∀ laz th, goal = CGoalL.next laz th → WalkP lok0 gs.g.bo laz) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n1 k) goal region gs := by
  cases goal with
  | next laz th =>
    obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
    intro x mono sup hs hX
    refine ⟨x, hYr x, ?_⟩
    have hx : czSx x gs.soft = x := by unfold czSx; rw [← hs]
    have hmd := comp_medeS hc hl hm x gs th k laz (hlok laz th rfl)
    rw [hx] at hmd
    rw [comp_run_n1_next_of k laz th region gs.g x mono sup
      ((medeLS th k laz gs).map fun p => (p.1, genNoun p.2.g (czSx x p.2.soft))) (by rw [hmd, Option.map_map]; rfl)]
    cases e : medeLS th k laz gs <;> simp [runLCS2, e, bind, StateT.bind, pure, StateT.pure, NextL.goal, czSx]
  | pick z o =>
    exact crxts_of_any hYr (by simp only [runLCS2]; rfl) (comp_run_n1A h7 k _ region gs.g (fun _ _ h => by cases h))
  | done =>
    exact crxts_of_any hYr (by simp only [runLCS2]; rfl) (comp_run_n1A h7 k _ region gs.g (fun _ _ h => by cases h))

/-- **A direct call whose formula is `safeFolFol` never runs `rq`.** -/
theorem callLS_congr_q {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] (env : CallEnv)
    (rp rq rq' : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) (hq : safeFolFol q = true) :
    callLS env rp rq p q (some (b, key)) sup goal region = callLS env rp rq' p q (some (b, key)) sup goal region := by
  simp only [callLS, hq, if_true]

/-- **On the soft tail call `runLCS2` is `runLCS`**: `%0` is lifted in both, and the formula
`%1 f` is `safeFolFol`, never run. -/
theorem runLCS2_softTail_eq (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (f : Noun)
    (b : Bell) (key : Option Noun) (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, key)))
        goal region
      = runLCS env snd msup (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) (some (b, key))) goal region := by
  have h0 : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n0 1)
      = runLCS env snd msup (Nomm.n0 1) := by
    funext g r; simp only [runLCS2, runLCS]
  simp only [runLCS2, runLCS, h0]
  exact callLS_congr_q env _ _ _ _ _ b key msup goal region rfl

/-- The link depends on the model only at its state. -/
theorem crxts_congr {R R' : Nomm → CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {gs : GenSf (TreapMap mugF)} (he : R n goal region gs = R' n goal region gs)
    (h : CompRunAtXTS R ctx X Y n goal region gs) : CompRunAtXTS R' ctx X Y n goal region gs := by
  intro x mono sup hs hX
  obtain ⟨x', hy, hr⟩ := h x mono sup hs hX
  exact ⟨x', hy, by rw [hr, he]⟩

/-- **The `%7` link on `runLCS2`** (the proof of `comp_run_n7TS`). -/
theorem comp_run_n7TS2 {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkS X Y)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (gs : GenSf (TreapMap mugF)) {Xq : GenRest → Noun → Noun → Prop}
    (hq : CompRunAtXTS (runLCS2 env snd (some p)) ctx Xq Y q goal region gs)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex gs1, runLCS2 env snd (some p) q goal region gs = some (nex, gs1) →
      CompRunAtXTS (runLCS2 env snd msup) ctx X Y p nex.goal region gs1) :
    CompRunAtXTS (runLCS2 env snd msup) ctx X Y (Nomm.n7 p q) goal region gs := by
  intro x mono sup hs hX
  obtain ⟨x1, hy1, h1⟩ := hq x mono (C (A 0) p.toNoun) hs (hXq x mono sup hX)
  simp only [crSubj, compCore] at h1
  simp only [Nomm.toNoun]
  rw [cr_disp_n7]
  cases e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd (some p) q goal region gs with
  | none =>
    rw [e] at h1
    refine ⟨x1, hy1, ?_⟩
    simp only [compCore]
    generalize comp.door = Dr at h1 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, runLCS2, e, bind, StateT.bind]
  | some r =>
    obtain ⟨nex, gs1⟩ := r
    rw [e] at h1
    obtain ⟨x2, hy2, h2⟩ := hp nex gs1 e { x1 with soft := softMapNoun gs1.soft } mono sup rfl
      (hYk.softX _ (hYk.pres hX hy1))
    refine ⟨x2, hYk.trans (hYk.softY _ hy1) hy2, ?_⟩
    simp only [crSubj, compCore] at h2 h1
    simp only [compCore]
    generalize comp.door = Dr at h1 h2 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, h2, runLCS2, e, bind, StateT.bind]

/-- **The cons case of `runLCS2` is `consM` at `MS`** (the case stated once on `M : RunSt`). -/
theorem runLCS2_cons (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.cons p q) goal region
      = consM MS env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) p q goal region := by
  cases goal <;> simp only [runLCS2, consM, consNextM, consTailM, consPickM, lift_S, bind_assoc, pure_bind]

/-- **The case `%10` of `runLCS2` is `tenM` at `MS`.** -/
theorem runLCS2_n10 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (a : Nat) (v q : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n10 a v q) goal region
      = tenM MS env.cod (runLCS2 env snd sup v) (runLCS2 env snd sup q) a v q goal region := by
  simp only [runLCS2, tenM, consTailM, lift_S]

/-- **The indirect call `[%2 p q ~]` and `[%12 p q]` of `runLCS2` are `indM` at `MS`** with `+kerf`
the step `kerfS` (track K47; track K51: over the flag `spy`, `indNomm`). -/
theorem runLCS2_ind (spy : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (indNomm spy p q) goal region
      = indM MS spy kerfS env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) p goal region := by
  cases spy <;>
    simp only [indNomm, runLCS2, callLS, indM, indKfM, indCallM, indPole, indRp, indRq, fiveTailM, lift_S]

/-- A `safe-nomm` clue has no direct call. -/
theorem callCode_safe (cod : Noun) (env : CallEnv) (n : Nomm) : safeNomm n = true → CallCode cod env n := by
  induction n with
  | cons p q ihp ihq => intro h; simp only [safeNomm, Bool.and_eq_true] at h; exact ⟨ihp h.1, ihq h.2⟩
  | n1 k => intro _; trivial
  | n11s tag q body ih => intro h; simp only [safeNomm, Bool.and_eq_true] at h; exact ih h.2
  | n11d tag hh q body ihh ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h; exact ⟨ihh h.1.2, ihq h.2⟩
  | mean => intro _; trivial
  | _ => intro h; simp [safeNomm] at h

/-- **What `+mede` keeps at a soft map** (a fact of the model alone): the counters do not go down
and `drop` stays off.  It is a theorem for every `k` (`medeKeepS_all`, track S1), so the class no
longer asks it (track K27). -/
def MedeKeepS (k : Noun) : Prop :=
  ∀ (th : Jmp) (laz : Lazy CSet) (gs gs' : GenSf (TreapMap mugF)) (o : Nat), gs.g.drop = false →
    medeLS th k laz gs = some (o, gs') → gs.g.re ≤ gs'.g.re ∧ gs.g.bo ≤ gs'.g.bo ∧ gs'.g.drop = false

/-- **The soft class on `runLCS2`** (track K23: over every goal).  The flag `dn` says that the
nomm is run under `%done` only (`dn = true`) or under any goal with `GInv` (`dn = false`).  The
direct call `[%2 [%0 1] [%1 f]]` with no key, SOFT OR NOT (track K34: the record `SoftCallOk` asks
the pill's `sof` to be the model's, it asked `&`), is a member under `%done`, and (tracks K27, K31) under
any goal with the code entry `env.cod b = some (env.pure b)` (for `+past` over a part that holds
it; a pure callee may be DROPPED, `comp_run_n2_softDrop`); its result invariant `GRes`
is the theorem `res_softTail2` of track S1, no longer a clause.  `%7 p q` runs `q` under the goal of the whole
and `p` under the goal `q` returns, so `p` is a member at `dn = false`; no `SoftFree`, no
`MedeAllAt`, no result hypothesis.  A `%11` whose atom tag is not `hint-static`, or whose cell tag
is not `hint-dynamic` with a `safe-nomm` clue, is its `q`.  Track K30: a `%11` whose cell tag IS
`hint-dynamic` (kept: `%spot`, `%slog`, ..) is a member where `+sound` on `q` is `snd` (`SoundAt`)
and `q` and the clue `h` are members under any goal (they run under `%next` goals).  The leaves are `%0` and `%1` (a `%1`
that runs under `%next` needs `MedeKeepS`, which is the theorem `medeKeepS_all`).  Track K24: `cons p q` and `%10 a v q`
(`a` not `0`) are members under any goal, their parts at `dn = false`.  Track K37: `%6 p q r` is a
member where it runs under `%done` (`dn = true`: the branch of `+run` where the goal is not `%next`):
the branches `q`, `r` run under the goal of the whole, so they are members at `dn` (a soft tail call
may stand in a branch: the exit branch of a loop), and the test `p` runs under `%pick`, at
`dn = false`.
Track K38: THE FLAG `dn = true` SAYS "NOT UNDER `%next`" (`%done` or `%pick`; it said `%done` only:
`linkM_six` held under both already).  So the test of a `%6` is a member at `dn = true`, and
`%5 p q` is a member at `dn = true` (`linkM_five` with the head `linkS_fiveHead`: `+re`, `+emit`;
under `%next` the head is `+collapse-lazy-atom`, not linked at a soft map), its parts at
`dn = false`.  The clause of the call is `SoftCallOk` and the code flag at either `dn` (it was
`dn = true ∨` the code flag): a call may be the test of a `%6`, where `+past-fork` reads it.
Tracks K40, K41: `%4`, `%3` and `%5` ARE MEMBERS AT EITHER FLAG (under `%next` their head is
`+collapse-lazy-atom`, linked at every soft map: `linkS_cla`; `linkM_four`, `linkM_three`,
`linkM_five` with `linkS_fiveHead` hold at every goal).  So the flag is read by `%6` alone.
Track K43: `%6 p q r` IS A MEMBER AT THE FLAG `false` where `+sound` on the two branches is `snd`
(`SoundAt`: the test of `+kerf` runs `+soft-fork`), by `linkS_sixNext` (track K42); its three parts
are at the flag of the whole (at `false` the test too: the fork branch runs it under a `%next`
goal).  What the case asks besides is a theorem of the class: `noAx0_softChain` (no `%10` at axis
`0`, for `+leap`), `callCode_softChain` (`+past-fork`).  The class no longer has the parameter
`region` (no clause read it): the case under `%next` runs its branches in the regions
`rid :: region`, so `comp_run_softChain2` holds in every region.
Track K43, second step: THE CLUE OF A DROPPED CELL-TAG HINT is `safe-nomm` (it is not run) OR A
MEMBER at the flag `false` (it runs under `[%next bunt then]` after `+past`, then `+copy`:
`linkM_n11d_nd` at `MS`).
Track K43, third step: `%mean` WITH A CONSTANT (`+mean-konst` gives `[~ n]`: the trap's bell is pure
and its product known) is a member under any goal, where the code entry of the bell is pure,
`+sound` on `q` and on the trap `p` is `snd`, and `snd p [%none ~]` holds (so `+soft-new` is not
reached); `q` and the trap at the flag `false` (`comp_run_mean_no` at `MS`, `cmRest_of`,
`res_cmFrom`).  Track K44: it IS in the shape `softForm` where `kp` holds, and its static source
is the soft disjunct of `OneStat`, which asks of a `%mean` what the hinted one asks (the constant
and the code entry of the trap: `softChain_form`, `hM`).
Track K46: `%mean` WITH A COMPUTED TRAP (`+mean-konst` gives `~`) IS A MEMBER, at either answer of
`+sound` on the trap at the need of its bell.  The clause asks `SoftMeanOk` at the trap's bell (the
code entry where the node has a constant; `b-ned`; with no constant the `call.cole` entry and the
step of `+callee-need` at every rest, as `SoftCallOk` asks at a direct call), `+sound` on `q` and on
the trap is `snd`, and the two parts at the flag `false`.  The link is `comp_run_mean_no` at `MS`
against the step `cmArgS` of the push of `nex-arg` (`runLCS2_mean`, `cmArgOk_S`, `cmArgRes_S`:
`+soft-new` of kind `%mean`, then `+soft-bond`, where `+sound` says no).  ON A CONSTANT the clause
still asks `snd p [%none ~]` (the link does not use it since K46: the Hoon and the model run
`+soft-new` on a constant whose trap is not sound; but no such compile was ever executed, and at
`snd := sfSnd cod` it cannot exist, `sfSnd_none`, so the conjunct keeps an unexecuted case out and
costs nothing).
Track K49: THE DIRECT CALL IS ONE CLAUSE OVER `p`, `q` AND THE MEMO KEY (it was `[%2 [%0 1] [%1 f]
[~ b ~]]`: the instance, the class of `[%0 1]` and of `[%1 f]` being `True`): the record
`SoftCallOk` at `p`, `q`, the key, the code flag, the two parts at the flag `false` (both run under
`%next` goals).  The link is `comp_run_n2_softPart` (the parts as `PartM MS`, at a key K48's
`keyBlockS`), the result `res_callLS`.  TWO COMBINATIONS ARE KEPT OUT, by the last conjunct,
because nothing executed them: a memo key at other `p`, `q` (the compiler makes a key only at
`[%0 1]`, `[%1 f]`, Hoon line 2713), and the DROPPED call (a pure callee under `%next` with a
none-equivalent need) at other `p`, `q`: where the callee is pure the call is `[%2 [%0 1] [%1 f]]`
(its link is `comp_run_n2_softDrop`).  A memo key as the last call under `%done`
at a non-empty soft map IS inside: executed by K49 (inputs `w1`, `w3`).  Track K50: THE DROPPED
CALL AT A MEMO KEY IS INSIDE (the clause had one more conjunct, "a keyed callee is not pure"; the
corpus has pure keyed callees, and the test of the drop stands before the read of the key):
executed first on built inputs (`v5`, `v6`: `~+` around a pure callee whose product is not used,
at an empty and at a non-empty soft map), and `comp_run_n2_softDrop` is at any key. -/
def SoftChainOk2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (cod ctx : Noun) (E : GenRest → Prop)
    (Y : GenRest → GenRest → Prop) : Bool → Option Nomm → Nomm → Prop
  | _, msup, Nomm.n2 p q (some (b, key)) => SoftCallOk env cod ctx E msup p q b key Y ∧
      env.cod b = some (env.pure b) ∧
      SoftChainOk2 env snd cod ctx E Y false msup p ∧ SoftChainOk2 env snd cod ctx E Y false msup q ∧
      (key.isSome = true ∨ env.pure b = true → p = Nomm.n0 1 ∧ ∃ f, q = Nomm.n1 f)
  | _, msup, Nomm.n2 p q Option.none => SoftChainOk2 env snd cod ctx E Y false msup p ∧
      SoftChainOk2 env snd cod ctx E Y false msup q
  | _, msup, Nomm.n12 p q => SoftChainOk2 env snd cod ctx E Y false msup p ∧
      SoftChainOk2 env snd cod ctx E Y false msup q
  | dn, msup, Nomm.n7 p q => SoftChainOk2 env snd cod ctx E Y dn (some p) q ∧
      SoftChainOk2 env snd cod ctx E Y false msup p
  | dn, msup, Nomm.n11s tag q _ =>
      (hintStatic tag = false ∧ SoftChainOk2 env snd cod ctx E Y dn msup q) ∨
      (hintStatic tag = true ∧ SoundAt ctx snd q ∧ SoftChainOk2 env snd cod ctx E Y false msup q)
  | dn, msup, Nomm.n11d tag h q _ =>
      (hintDynamic tag = false ∧ (safeNomm h = true ∨ SoftChainOk2 env snd cod ctx E Y false msup h) ∧
        SoftChainOk2 env snd cod ctx E Y dn msup q) ∨
      (hintDynamic tag = true ∧ SoundAt ctx snd q ∧ SoftChainOk2 env snd cod ctx E Y false msup q ∧
        SoftChainOk2 env snd cod ctx E Y false msup h)
  | dn, msup, Nomm.n6 p q r => (dn = true ∨ (SoundAt ctx snd q ∧ SoundAt ctx snd r)) ∧
      SoftChainOk2 env snd cod ctx E Y dn msup p ∧
      SoftChainOk2 env snd cod ctx E Y dn msup q ∧ SoftChainOk2 env snd cod ctx E Y dn msup r
  | _, msup, Nomm.n5 p q => SoftChainOk2 env snd cod ctx E Y false msup p ∧
      SoftChainOk2 env snd cod ctx E Y false msup q
  | _, msup, Nomm.n3 p => SoftChainOk2 env snd cod ctx E Y false msup p
  | _, msup, Nomm.n4 p => SoftChainOk2 env snd cod ctx E Y false msup p
  | _, msup, Nomm.cons p q => SoftChainOk2 env snd cod ctx E Y false msup p ∧
      SoftChainOk2 env snd cod ctx E Y false msup q
  | _, msup, Nomm.n10 a v q => a ≠ 0 ∧ SoftChainOk2 env snd cod ctx E Y false msup v ∧
      SoftChainOk2 env snd cod ctx E Y false msup q
  | _, msup, Nomm.mean p b q _ k => SoftMeanOk env cod ctx E Y b k ∧
      ((meanKonst env b k).isSome = true → snd p NeedOrd.none = true) ∧
      SoundAt ctx snd q ∧ SoundAt ctx snd p ∧
      SoftChainOk2 env snd cod ctx E Y false msup p ∧ SoftChainOk2 env snd cod ctx E Y false msup q
  | _, _, Nomm.n0 _ => True
  | _, _, Nomm.n1 _ => True

/-- **The push of `sof` gives the loobean of the model's `sof`, soft or not** (track K34; the last
field of `SoftCallOk` through `softCallOk_of_step`, at every rest and every ring): `sof_test`, where
the model's `+sound-far` returns on `(made p sup)`, `less.b` is not `%void`, the callees of `p` and
`q` have code entries, and `env.sof` is the test at that call (`SofIsTest`).  At `env.sof .. = true`
it is the SCC side's `sofRetS_of_test`, at `false` and no ring `sofRetN_of_test`. -/
theorem sofRetS_test (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) (hsf : SfClosed (nommOf cod) 3 (made p msup))
    (hk : b.less ≠ Sock.void) (he : SofIsTest env cod msup p q b nb) (x : GenRest) (rin : Option Noun) :
    SofRetS env msup ctx p q b nb x rin (env.sof (made p msup) p q b nb) := by
  intro g SV SN PV goalN regionN
  have h := sof_test h7 hcode env msup p q b nb env.sure x (A 1) (unitNoun id rin) hcp hcq hsf hk g SV SN PV goalN
    regionN
  rw [he]
  exact h

/-- **The direct calls of a member have code entries with the flag the model reads**, so `+past`
and `+past-fork` over it are the model's (`pastAt_code`, `pastForkAt_code`).  Track K38: at either
flag (it was at `dn = false`; the clause of the call holds the code flag at both now). -/
theorem callCode_softChain {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} : ∀ (n : Nomm) (dn : Bool) (msup : Option Nomm),
      SoftChainOk2 env snd cod ctx E Y dn msup n → CallCode cod env n
  | Nomm.n7 p q, dn, msup, ⟨hq, hp⟩ => ⟨callCode_softChain p false msup hp, callCode_softChain q dn (some p) hq⟩
  | Nomm.cons p q, _, msup, ⟨hp, hq⟩ => ⟨callCode_softChain p false msup hp, callCode_softChain q false msup hq⟩
  | Nomm.n10 _ v q, _, msup, ⟨_, hv, hq⟩ => ⟨callCode_softChain v false msup hv, callCode_softChain q false msup hq⟩
  | Nomm.n11s _ q _, dn, msup, hc => by
    rcases hc with ⟨_, hq⟩ | ⟨_, _, hq⟩
    · exact callCode_softChain q dn msup hq
    · exact callCode_softChain q false msup hq
  | Nomm.n11d _ h q _, dn, msup, hc => by
    rcases hc with ⟨_, hsafe | hh, hq⟩ | ⟨_, _, hq, hh⟩
    · exact ⟨callCode_safe cod env h hsafe, callCode_softChain q dn msup hq⟩
    · exact ⟨callCode_softChain h false msup hh, callCode_softChain q dn msup hq⟩
    · exact ⟨callCode_softChain h false msup hh, callCode_softChain q false msup hq⟩
  | Nomm.n6 p q r, dn, msup, ⟨_, hp, hq, hr⟩ =>
    ⟨callCode_softChain p dn msup hp, callCode_softChain q dn msup hq, callCode_softChain r dn msup hr⟩
  | Nomm.n5 p q, _, msup, ⟨hp, hq⟩ => ⟨callCode_softChain p false msup hp, callCode_softChain q false msup hq⟩
  | Nomm.n3 p, _, msup, hp => callCode_softChain p false msup hp
  | Nomm.n4 p, _, msup, hp => callCode_softChain p false msup hp
  | Nomm.n0 _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _ => trivial
  | Nomm.n2 p q (some (b, key)), _, msup, ⟨hok, hc, hp, hq, _⟩ =>
    ⟨⟨hok.1, hc⟩, callCode_softChain p false msup hp, callCode_softChain q false msup hq⟩
  | Nomm.n2 p q Option.none, _, msup, ⟨hp, hq⟩ =>
    ⟨trivial, callCode_softChain p false msup hp, callCode_softChain q false msup hq⟩
  | Nomm.n12 _ _, _, _, _ => trivial
  | Nomm.mean _ _ _ _ _, _, _, _ => trivial

/-- `+safe-nomm` has no `%10` at all. -/
theorem noAx0_safe : ∀ (n : Nomm), safeNomm n = true → Bake.NoAx0 n
  | Nomm.cons p q, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    exact ⟨noAx0_safe p h.1, noAx0_safe q h.2⟩
  | Nomm.n1 _, _ => trivial
  | Nomm.n11s _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    exact noAx0_safe q h.2
  | Nomm.n11d _ hh q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    exact ⟨noAx0_safe hh h.1.2, noAx0_safe q h.2⟩
  | Nomm.mean p _ q _ _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    exact ⟨noAx0_safe p h.1, noAx0_safe q h.2⟩
  | Nomm.n0 _, h => by simp [safeNomm] at h
  | Nomm.n2 _ _ _, h => by simp [safeNomm] at h
  | Nomm.n3 _, h => by simp [safeNomm] at h
  | Nomm.n4 _, h => by simp [safeNomm] at h
  | Nomm.n5 _ _, h => by simp [safeNomm] at h
  | Nomm.n6 _ _ _, h => by simp [safeNomm] at h
  | Nomm.n7 _ _, h => by simp [safeNomm] at h
  | Nomm.n10 _ _ _, h => by simp [safeNomm] at h
  | Nomm.n12 _ _, h => by simp [safeNomm] at h

/-- **A member has no `%10` at axis `0`** (track K43: what `+leap` asks of the branches of a `%6`
under `%next`): the clause of `%10` asks it, a clue that is not run is `safe-nomm`, and the formula
of the direct call is `[%0 1] [%1 f]`. -/
theorem noAx0_softChain {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {cod ctx : Noun} {E : GenRest → Prop}
    {Y : GenRest → GenRest → Prop} : ∀ (n : Nomm) (dn : Bool) (msup : Option Nomm),
      SoftChainOk2 env snd cod ctx E Y dn msup n → Bake.NoAx0 n
  | Nomm.n7 p q, dn, msup, ⟨hq, hp⟩ => ⟨noAx0_softChain p false msup hp, noAx0_softChain q dn (some p) hq⟩
  | Nomm.cons p q, _, msup, ⟨hp, hq⟩ => ⟨noAx0_softChain p false msup hp, noAx0_softChain q false msup hq⟩
  | Nomm.n10 _ v q, _, msup, ⟨ha, hv, hq⟩ => ⟨ha, noAx0_softChain v false msup hv, noAx0_softChain q false msup hq⟩
  | Nomm.n11s _ q _, dn, msup, hc => by
    rcases hc with ⟨_, hq⟩ | ⟨_, _, hq⟩
    · exact noAx0_softChain q dn msup hq
    · exact noAx0_softChain q false msup hq
  | Nomm.n11d _ h q _, dn, msup, hc => by
    rcases hc with ⟨_, hsafe | hh, hq⟩ | ⟨_, _, hq, hh⟩
    · exact ⟨noAx0_safe h hsafe, noAx0_softChain q dn msup hq⟩
    · exact ⟨noAx0_softChain h false msup hh, noAx0_softChain q dn msup hq⟩
    · exact ⟨noAx0_softChain h false msup hh, noAx0_softChain q false msup hq⟩
  | Nomm.n6 p q r, dn, msup, ⟨_, hp, hq, hr⟩ =>
    ⟨noAx0_softChain p dn msup hp, noAx0_softChain q dn msup hq, noAx0_softChain r dn msup hr⟩
  | Nomm.n5 p q, _, msup, ⟨hp, hq⟩ => ⟨noAx0_softChain p false msup hp, noAx0_softChain q false msup hq⟩
  | Nomm.n3 p, _, msup, hp => noAx0_softChain p false msup hp
  | Nomm.n4 p, _, msup, hp => noAx0_softChain p false msup hp
  | Nomm.n0 _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _ => trivial
  | Nomm.n2 p q (some (b, key)), _, msup, ⟨_, _, hp, hq, _⟩ =>
    ⟨noAx0_softChain p false msup hp, noAx0_softChain q false msup hq⟩
  | Nomm.n2 p q Option.none, _, msup, ⟨hp, hq⟩ =>
    ⟨noAx0_softChain p false msup hp, noAx0_softChain q false msup hq⟩
  | Nomm.n12 p q, _, msup, ⟨hp, hq⟩ =>
    ⟨noAx0_softChain p false msup hp, noAx0_softChain q false msup hq⟩
  | Nomm.mean p _ q _ _, _, msup, ⟨_, _, _, _, hp, hq⟩ =>
    ⟨noAx0_softChain p false msup hp, noAx0_softChain q false msup hq⟩

/-- A lifted run in the soft monad: its result on the `Gen`. -/
theorem liftS_some {α : Type} {m : CM (TreapMap mugF) α} {gs gs1 : GenSf (TreapMap mugF)} {a : α}
    (h : liftS m gs = some (a, gs1)) : m gs.g = some (a, gs1.g) := by
  simp only [liftS] at h
  obtain ⟨⟨a', g⟩, e2, e3⟩ := Option.map_eq_some_iff.1 h
  cases e3
  exact e2

/-- **The indirect call and `%12` at the soft state, from the parts** (tracks K47, K51: `linkM_ind`
at `MS` with `+kerf` the step `kerfS`, `runLCS2_ind`, `res_indM`): the two conjuncts of
`comp_run_softChain2` at `indNomm spy p q`. -/
theorem softChain_ind (spy : Bool) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (hYS : ∀ msup, YOkS (XN E msup) Y) (msup : Option Nomm) (p q : Nomm) (region : List Nat)
    (P : PartM MS (runLCS2 env snd msup p) ctx env.cod (XN E msup) Y p region)
    (Q : PartM MS (runLCS2 env snd msup q) ctx env.cod (XN E msup) Y q region) (goal : CGoalL CSet) :
    (∀ gs, GInv gs.g goal →
        CompRunAtXTS (runLCS2 env snd msup) ctx (XN E msup) Y (indNomm spy p q) goal region gs) ∧
      (∀ (gs : GenSf (TreapMap mugF)) nex gs1, GInv gs.g goal →
        runLCS2 env snd msup (indNomm spy p q) goal region gs = some (nex, gs1) → GRes gs.g goal gs1.g nex) := by
  refine ⟨fun gs hi => crxts_congr (R := fun _ => indM MS spy kerfS env.cod _ _ p) (by rw [runLCS2_ind])
    (linkM_S.1 (linkM_ind MS spy (yOkM_S (hYS msup)) h7 hcode env.cod kerfS (kerfS_at h7) kerfS_res _ _ p q region P Q
      goal gs hi)), fun gs nex gs1 hi h => ?_⟩
  rw [runLCS2_ind] at h
  exact res_indM kerfS_res P.res Q.res goal gs gs1 nex hi h

/-- **The soft class on the fixed model, over every goal** (track K23): a `SoftChainOk2` nomm, on
every goal with the invariant `GInv` (under `%done` only at `dn = true`) and at every soft map,
has the soft-shape link against `runLCS2 env snd msup` and returns a goal with the invariant
(`GRes`).  The `%7` case takes the induction hypothesis for its subject.  Track K38: at `dn = true`
on every goal that is not `%next` (it was `%done` only), with the cases `%5` and the test of `%6`
at `dn = true`. -/
theorem comp_run_softChain2 (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (E : GenRest → Prop) (Y : GenRest → GenRest → Prop)
    (hYS : ∀ msup, YOkS (XN E msup) Y) :
    ∀ (n : Nomm) (dn : Bool) (msup : Option Nomm), SoftChainOk2 env snd cod ctx E Y dn msup n →
      ∀ goal : CGoalL CSet, (dn = true → ∀ laz th, goal ≠ CGoalL.next laz th) → ∀ region : List Nat,
      (∀ gs, GInv gs.g goal → CompRunAtXTS (runLCS2 env snd msup) ctx (XN E msup) Y n goal region gs) ∧
      (∀ (gs : GenSf (TreapMap mugF)) nex gs1, GInv gs.g goal → runLCS2 env snd msup n goal region gs = some (nex, gs1) →
        GRes gs.g goal gs1.g nex)
  | Nomm.n7 p q, dn, msup, ⟨hq, hp⟩, goal, hg, region => by
    have IHq := comp_run_softChain2 h7 hcode env snd E Y hYS q dn (some p) hq goal hg region
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
    refine ⟨fun gs hi => comp_run_n7TS2 (hYS msup) env snd msup p q goal region gs (IHq.1 gs hi)
      (fun x mono sup hX => ⟨hX.1, hX.2.1, rfl⟩)
      (fun nex gs1 e => (IHp nex.goal).1 gs1 (IHq.2 gs nex gs1 hi e).2.2.1), fun gs nex gs1 hi h => ?_⟩
    simp only [runLCS2] at h
    obtain ⟨⟨nex1, gs'⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
    have R1 := IHq.2 gs nex1 gs' hi e1
    exact gres_comp R1 ((IHp nex1.goal).2 gs' nex gs1 R1.2.2.1 h)
  | Nomm.n11s tag q body, dn, msup, hc, goal, hg, region => by
    rcases hc with ⟨hs, hq⟩ | ⟨hst, hs, hq⟩
    · have IH := comp_run_softChain2 h7 hcode env snd E Y hYS q dn msup hq goal hg region
      refine ⟨fun gs hi => crxts_n11s_drop env snd msup hs q body goal region gs (IH.1 gs hi), fun gs nex gs1 hi h => ?_⟩
      have e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n11s tag q body) goal region gs
          = runLCS2 env snd msup q goal region gs := by simp only [runLCS2, hs, Bool.not_false, if_true]
      exact IH.2 gs nex gs1 hi (e ▸ h)
    · -- the kept tag (track K51: `%bout`, `%xray`): `q` runs under a `%next` goal, at `dn = false`
      -- (`crxts_n11s_kept`, the goal of `q` by `ck_steps`, the result by `res_ckFrom`)
      have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun e => by cases e) region
      have Qr : ResM MS (runLCS2 env snd msup q) region := fun goal' gs nex gs' hi e => (IHq goal').2 gs nex gs' hi e
      refine ⟨fun gs hi => crxts_n11s_kept h7 env snd msup (hYS msup).refl hst q body goal region gs hs
        (fun nex0 g1 nex1 g2 e0 e1 => (IHq _).1 _
          (ck_steps (M := MS) (snd := snd) (tag := tag) (body := body) Qr hi e0 e1
            (⟨cfEmitG (ckEpil tag body nex1.th) g2, gs.soft⟩ : GenSf (TreapMap mugF)) rfl).1), fun gs nex gs1 hi h' => ?_⟩
      have e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n11s tag q body) goal region gs
          = (MS.lift (simpleNextL goal) >>= ckFrom MS (runLCS2 env snd msup) snd q tag body region) gs := by
        simp only [runLCS2, hst, Bool.not_true, Bool.false_eq_true, if_false]; rfl
      exact res_ckFrom Qr goal gs nex gs1 hi (e ▸ h')
  | Nomm.n11d tag h q body, dn, msup, hc, goal, hg, region => by
    rcases hc with ⟨hdy, hcl, hq⟩ | ⟨hdy, hs, hq, hh⟩
    · -- the dropped tag; track K43: a clue that is not `safe-nomm` is a member under any goal
      have IH := comp_run_softChain2 h7 hcode env snd E Y hYS q dn msup hq goal hg region
      have H : safeNomm h = false → PartM MS (runLCS2 env snd msup h) ctx env.cod (XN E msup) Y h region := fun hsf => by
        have hh : SoftChainOk2 env snd cod ctx E Y false msup h := hcl.resolve_left (by rw [hsf]; exact Bool.false_ne_true)
        have IHh := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS h false msup hh goal' (fun e => by cases e) region
        exact ⟨fun goal' gs hi => (IHh goal').1 gs hi, fun goal' gs nex gs' hi e => (IHh goal').2 gs nex gs' hi e,
          pastAt_code h7 hcode env (callCode_softChain h false msup hh)⟩
      have L := linkM_n11d_nd MS h7 (R := runLCS2 env snd msup) (yOkM_S (hYS msup)) (cod := env.cod) hdy h q body region goal
        (fun gs => by simp only [runLCS2, hdy, Bool.not_false, if_true]; rfl) (fun gs hi => IH.1 gs hi) IH.2 H
      exact ⟨fun gs hi => L.1 gs hi, fun gs nex gs1 hi h' => L.2 gs nex gs1 hi h'⟩
    · -- the kept tag (track K30): `q` and the clue `h` run under `%next` goals, at `dn = false`
      have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun e => by cases e) region
      have IHh := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS h false msup hh goal' (fun e => by cases e) region
      have Qr : ResM MS (runLCS2 env snd msup q) region := fun goal' gs nex gs' hi e => (IHq goal').2 gs nex gs' hi e
      have Hr : ResM MS (runLCS2 env snd msup h) region := fun goal' gs nex gs' hi e => (IHh goal').2 gs nex gs' hi e
      refine ⟨fun gs hi => crxts_n11d_kept h7 env snd msup (hYS msup) hdy h q body goal region gs hs
        (fun nex0 g1 nex1 g2 e0 e1 => cdRest_of (M := MS) (fun goal' gs' hi' => (IHq goal').1 gs' hi') Qr
          (fun goal' gs' hi' => (IHh goal').1 gs' hi') Hr hi e0 e1), fun gs nex gs1 hi h' => ?_⟩
      have e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n11d tag h q body) goal region gs
          = (MS.lift (simpleNextL goal) >>= cdFrom MS (runLCS2 env snd msup) snd q h tag body region) gs := by
        simp only [runLCS2, hdy, Bool.not_true, Bool.false_eq_true, if_false]; rfl
      exact res_cdFrom Qr Hr goal gs nex gs1 hi (e ▸ h')
  | Nomm.n6 p q r, dn, msup, ⟨hor, hp, hq, hr⟩, goal, hg, region => by
    by_cases hnx : ∃ laz th, goal = CGoalL.next laz th
    · -- track K43: under `%next` (the flag is `false`), `linkS_sixNext`: the test at every goal, the
      -- branches at every goal in the regions `rid :: region`
      obtain ⟨laz, th, rfl⟩ := hnx
      have hdn : dn = false := by
        cases dn with
        | false => rfl
        | true => exact absurd rfl (hg rfl laz th)
      subst hdn
      obtain ⟨hsq, hsr⟩ := hor.resolve_left (fun e => by cases e)
      have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
      have IHq := fun (rid : Nat) goal' =>
        comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun h => by cases h) (rid :: region)
      have IHr := fun (rid : Nat) goal' =>
        comp_run_softChain2 h7 hcode env snd E Y hYS r false msup hr goal' (fun h => by cases h) (rid :: region)
      have H := fun (gs : GenSf (TreapMap mugF)) (hi : GInv gs.g (CGoalL.next laz th)) =>
        linkS_sixNext (yOkM_S (hYS msup)) h7 env snd msup p q r region
          (pastForkAt_code h7 hcode env (callCode_softChain p false msup hp)) hsq hsr
          (noAx0_softChain q false msup hq) (noAx0_softChain r false msup hr)
          (fun goal' s' hi' => (IHp goal').1 s' hi') (fun goal' s nex s' hi' e => (IHp goal').2 s nex s' hi' e)
          (fun rid goal' s' hi' => (IHq rid goal').1 s' hi') (fun rid goal' s nex s' hi' e => (IHq rid goal').2 s nex s' hi' e)
          (fun rid goal' s' hi' => (IHr rid goal').1 s' hi') (fun rid goal' s nex s' hi' e => (IHr rid goal').2 s nex s' hi' e)
          laz th gs hi
      exact ⟨fun gs hi => (H gs hi).1, fun gs nex gs1 hi h => (H gs hi).2 nex gs1 h⟩
    · -- track K37: `%6` where the goal is not `%next`; the branches at the goal; K38: the test under `%pick`
      have hng : ∀ laz th, goal ≠ CGoalL.next laz th := fun laz th e => hnx ⟨laz, th, e⟩
      have IHp := fun (z o : Jmp) => comp_run_softChain2 h7 hcode env snd E Y hYS p dn msup hp (CGoalL.pick z o)
        (fun _ _ _ e => by cases e) region
      have IHq := comp_run_softChain2 h7 hcode env snd E Y hYS q dn msup hq goal hg region
      have IHr := comp_run_softChain2 h7 hcode env snd E Y hYS r dn msup hr goal hg region
      have Pr : ∀ yes nuh, ResAt MS (runLCS2 env snd msup p) region (CGoalL.pick (jmp0 yes) (jmp0 nuh)) :=
        fun yes nuh gs nex gs' hi e => (IHp _ _).2 gs nex gs' hi e
      refine ⟨fun gs hi => crxts_congr (R := fun _ => sixM MS env.cod _ _ _ sixTailS p)
        (by rw [runLCS2_n6 env snd msup p q r _ hng])
        (linkM_S.1 (linkM_six MS (yOkM_S (hYS msup)) h7 env.cod _ _ _ sixTailS (linkS_sixTail h7) p q r region
          (pastForkAt_code h7 hcode env (callCode_softChain p dn msup hp)) goal hng
          (fun yes nuh s' hd => (IHp _ _).1 s' ⟨hd, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩) Pr
          (fun s' hi' => IHq.1 s' hi') (fun s nex s' hi' e => IHq.2 s nex s' hi' e)
          (fun s' hi' => IHr.1 s' hi') (fun s nex s' hi' e => IHr.2 s nex s' hi' e) gs hi)), fun gs nex gs1 hi h => ?_⟩
      rw [runLCS2_n6 env snd msup p q r _ hng] at h
      exact res_sixM Pr sixTailS_res goal (fun s nex s' hi' e => IHq.2 s nex s' hi' e)
        (fun s nex s' hi' e => IHr.2 s nex s' hi' e) hng gs gs1 nex hi h
  | Nomm.n5 p q, dn, msup, ⟨hp, hq⟩, goal, hg, region => by
    -- track K38: `%5` (the head off `%next` is `+re`, `+emit`); the parts at `dn = false`.  Track K41: at
    -- EVERY goal, the head under `%next` is `+collapse-lazy-atom` at the soft map (`linkS_fiveHead`)
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
    have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun h => by cases h) region
    have P : PartM MS (runLCS2 env snd msup p) ctx env.cod (XN E msup) Y p region :=
      ⟨fun goal' gs hi => (IHp goal').1 gs hi, fun goal' gs nex gs' hi h => (IHp goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain p false msup hp)⟩
    have Q : PartM MS (runLCS2 env snd msup q) ctx env.cod (XN E msup) Y q region :=
      ⟨fun goal' gs hi => (IHq goal').1 gs hi, fun goal' gs nex gs' hi h => (IHq goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain q false msup hq)⟩
    refine ⟨fun gs hi => crxts_congr (R := fun _ => fiveM MS env.cod _ _ fiveHeadS p) (by rw [runLCS2_n5])
      (linkM_S.1 (linkM_five MS (yOkM_S (hYS msup)) h7 hcode env.cod _ _ fiveHeadS p q region P Q goal
        (linkS_fiveHead h7 goal) (fiveHeadS_res goal) gs hi)), fun gs nex gs1 hi h => ?_⟩
    rw [runLCS2_n5] at h
    exact res_fiveM P.res Q.res goal (fiveHeadS_res goal) gs gs1 nex hi h
  | Nomm.n4 p, dn, msup, hp, goal, hg, region => by
    -- track K39: `%4` (the head off `%next` is `+re`, `+emit`); the part at `dn = false`.  Track K40: at
    -- EVERY goal, under `%next` `+collapse-lazy-atom` at the soft map (`linkS_cla`, `claS_res`)
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
    refine ⟨fun gs hi => crxts_congr (R := fun _ => fourM MS collapseLazyAtomLS (runLCS2 env snd msup p))
      (by rw [runLCS2_n4])
      (linkM_S.1 (linkM_four MS (yOkM_S (hYS msup)) h7 collapseLazyAtomLS _ p region goal
        (fun laz th _ => ⟨linkS_cla h7 laz th, claS_res laz th⟩)
        (fun r o s' hi' => (IHp _).1 s' hi') gs hi)), fun gs nex gs1 hi h => ?_⟩
    rw [runLCS2_n4] at h
    exact res_fourM (M := MS) (cla := collapseLazyAtomLS) (rp := runLCS2 env snd msup p) (region := region) goal
      (fun laz th _ => claS_res laz th)
      (fun r o s nex s' hi' e => (IHp _).2 s nex s' hi' e) gs gs1 nex hi h
  | Nomm.n3 p, dn, msup, hp, goal, hg, region => by
    -- track K39: `%3`; the part at `dn = false`.  Track K41: at EVERY goal, under `%next` `+none-equivalent`,
    -- then `p` at the goal itself or `+collapse-lazy-atom` at the soft map (`linkS_cla`, `claS_res`)
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
    refine ⟨fun gs hi => crxts_congr (R := fun _ => threeM MS collapseLazyAtomLS (runLCS2 env snd msup p))
      (by rw [runLCS2_n3])
      (linkM_S.1 (linkM_three MS (yOkM_S (hYS msup)) h7 collapseLazyAtomLS _ p region goal
        (fun laz th _ => ⟨linkS_cla h7 laz th, claS_res laz th⟩)
        (fun r o s' hi' => (IHp _).1 s' hi') gs hi (fun laz th _ _ => (IHp goal).1 gs hi))), fun gs nex gs1 hi h => ?_⟩
    rw [runLCS2_n3] at h
    exact res_threeM (M := MS) (cla := collapseLazyAtomLS) (rp := runLCS2 env snd msup p) (region := region) goal
      (fun laz th _ => claS_res laz th) (fun laz th _ _ s nex s' hi' e => (IHp goal).2 s nex s' hi' e)
      (fun r o s nex s' hi' e => (IHp _).2 s nex s' hi' e) gs gs1 nex hi h
  | Nomm.cons p q, dn, msup, ⟨hp, hq⟩, goal, hg, region => by
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
    have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun h => by cases h) region
    have P : PartM MS (runLCS2 env snd msup p) ctx env.cod (XN E msup) Y p region :=
      ⟨fun goal' gs hi => (IHp goal').1 gs hi, fun goal' gs nex gs' hi h => (IHp goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain p false msup hp)⟩
    have Q : PartM MS (runLCS2 env snd msup q) ctx env.cod (XN E msup) Y q region :=
      ⟨fun goal' gs hi => (IHq goal').1 gs hi, fun goal' gs nex gs' hi h => (IHq goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain q false msup hq)⟩
    refine ⟨fun gs hi => crxts_congr (R := fun _ => consM MS env.cod _ _ p q) (by rw [runLCS2_cons])
      (linkM_S.1 (linkM_cons MS (yOkM_S (hYS msup)) h7 hcode env.cod _ _ p q region P Q goal gs hi)), fun gs nex gs1 hi h => ?_⟩
    rw [runLCS2_cons] at h
    exact res_consM P.res Q.res goal gs nex gs1 hi h
  | Nomm.n12 p q, dn, msup, ⟨hp, hq⟩, goal, hg, region => by
    -- track K51: `%12` (`softChain_ind` at the flag `true`: the indirect call's proof with the `%spy` block)
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
    have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun h => by cases h) region
    exact softChain_ind true h7 hcode env snd E Y hYS msup p q region
      ⟨fun goal' gs hi => (IHp goal').1 gs hi, fun goal' gs nex gs' hi h => (IHp goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain p false msup hp)⟩
      ⟨fun goal' gs hi => (IHq goal').1 gs hi, fun goal' gs nex gs' hi h => (IHq goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain q false msup hq)⟩ goal
  | Nomm.n10 a v q, dn, msup, ⟨ha, hv, hq⟩, goal, hg, region => by
    have IHv := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS v false msup hv goal' (fun h => by cases h) region
    have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun h => by cases h) region
    have V : PartM MS (runLCS2 env snd msup v) ctx env.cod (XN E msup) Y v region :=
      ⟨fun goal' gs hi => (IHv goal').1 gs hi, fun goal' gs nex gs' hi h => (IHv goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain v false msup hv)⟩
    have Q : PartM MS (runLCS2 env snd msup q) ctx env.cod (XN E msup) Y q region :=
      ⟨fun goal' gs hi => (IHq goal').1 gs hi, fun goal' gs nex gs' hi h => (IHq goal').2 gs nex gs' hi h,
        pastAt_code h7 hcode env (callCode_softChain q false msup hq)⟩
    refine ⟨fun gs hi => crxts_congr (R := fun _ => tenM MS env.cod _ _ a v q) (by rw [runLCS2_n10])
      (linkM_S.1 (linkM_ten MS (yOkM_S (hYS msup)) h7 hcode env.cod _ _ a ha v q region V Q goal gs hi)), fun gs nex gs1 hi h => ?_⟩
    rw [runLCS2_n10] at h
    exact res_tenM ha V.res Q.res goal gs nex gs1 hi h
  | Nomm.mean p b q body k, dn, msup, ⟨⟨hcd, bned, hb, hst⟩, _, hsq, hs, hp, hq⟩, goal, hg, region => by
    -- track K43: `%mean` with a constant (`comp_run_mean_no` at `MS`; `CmRest` from the parts, `cmRest_of`);
    -- track K46: constant or not, at either answer of `+sound` on the trap, through the step `cmArgS` of
    -- the push of `nex-arg` (`runLCS2_mean`, `cmArgOk_S`, `cmArgRes_S`); the head from `SoftMeanOk`
    have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun e => by cases e) region
    have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun e => by cases e) region
    have Qr : ResM MS (runLCS2 env snd msup q) region := fun goal' gs nex gs' hi e => (IHq goal').2 gs nex gs' hi e
    have Pr : ResM MS (runLCS2 env snd msup p) region := fun goal' gs nex gs' hi e => (IHp goal').2 gs nex gs' hi e
    have e := runLCS2_mean env snd msup (p := p) (q := q) (body := body) hb goal region
    refine ⟨fun gs hi => comp_run_mean_no MS h7 hcode env (R := runLCS2 env snd msup) snd (X := XN E msup)
      (fun hX => Or.inr hX.2.1) p q b body k (meanKonst env b k) bned (cmArgS snd p b body bned region)
      goal region gs rfl hcd (fun _ _ _ _ hX => hX.2.1)
      (fun x _ _ hx hX => softMeanOk_need h7 (hYS msup).refl hb hst gs x hx hX.1) (congrFun e gs) hsq
      (yOkM_S (hYS msup)) (cmArgOk_S h7 (yOkM_S (hYS msup)) p q b body k region bned hs)
      (fun subNed ga nex4 g1 nex5 g2 ea e0 e1 => cmRest_of (M := MS) (fun goal' gs' hi' => (IHq goal').1 gs' hi') Qr
        (fun goal' gs' hi' => (IHp goal').1 gs' hi') Pr (cmArgRes_S snd p b body bned region) hi ea e0 e1),
      fun gs nex gs1 hi h' => ?_⟩
    rw [e] at h'
    exact res_cmFrom Qr Pr (cmArgRes_S snd p b body bned region) goal gs nex gs1 hi h'
  | Nomm.n0 ax, dn, msup, _, goal, hg, region =>
    ⟨fun gs hi => crxts_n0 h7 env snd msup (hYS msup).refl ax goal region gs
        (fun laz th e => by subst e; exact crInvL_lok (crInvL_of_gInv hi) 0),
      fun gs nex gs1 hi h => res_n0 env msup ax region goal gs.g gs1.g nex hi
        (liftS_some (by simpa only [runLCS2] using h))⟩
  | Nomm.n1 k, dn, msup, hok, goal, hg, region => by
    refine ⟨fun gs hi => crxts_n1 h7 env snd msup (hYS msup).refl k goal region gs
      (fun laz th e => by subst e; exact crInvL_lok (crInvL_of_gInv hi) gs.g.bo), fun gs nex gs1 hi h => ?_⟩
    cases goal with
    | next laz th =>
      simp only [runLCS2] at h
      obtain ⟨⟨o, gs'⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨l, b, d⟩ := medeKeepS_all k th laz gs gs' o hi.2.1 e1
      exact gres_bunt l b d (jmpIn_jmp0 _ _)
    | pick z o =>
      exact res_n1 env msup k region _ gs.g gs1.g nex hi (liftS_some (by simpa only [runLCS2] using h))
    | done =>
      exact res_n1 env msup k region _ gs.g gs1.g nex hi (liftS_some (by simpa only [runLCS2] using h))
  | Nomm.n2 p q info, dn, msup, h, goal, hg, region => by
    have parts : ∀ (hp : SoftChainOk2 env snd cod ctx E Y false msup p) (hq : SoftChainOk2 env snd cod ctx E Y false msup q),
        PartM MS (runLCS2 env snd msup p) ctx env.cod (XN E msup) Y p region ∧
          PartM MS (runLCS2 env snd msup q) ctx env.cod (XN E msup) Y q region := fun hp hq => by
      have IHp := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS p false msup hp goal' (fun h => by cases h) region
      have IHq := fun goal' => comp_run_softChain2 h7 hcode env snd E Y hYS q false msup hq goal' (fun h => by cases h) region
      exact ⟨⟨fun goal' gs hi => (IHp goal').1 gs hi, fun goal' gs nex gs' hi h => (IHp goal').2 gs nex gs' hi h,
          pastAt_code h7 hcode env (callCode_softChain p false msup hp)⟩,
        ⟨fun goal' gs hi => (IHq goal').1 gs hi, fun goal' gs nex gs' hi h => (IHq goal').2 gs nex gs' hi h,
          pastAt_code h7 hcode env (callCode_softChain q false msup hq)⟩⟩
    rcases info with _ | ⟨b, key⟩
    · -- track K47: the indirect call (`softChain_ind` at the flag `false`)
      simp only [SoftChainOk2] at h
      obtain ⟨P, Q⟩ := parts h.1 h.2
      exact softChain_ind false h7 hcode env snd E Y hYS msup p q region P Q goal
    · -- track K49: the direct call at any `p`, `q` and any memo key (`comp_run_n2_softPart`, `res_callLS`); the
      -- dropped call (K31) only at `[%2 [%0 1] [%1 f]]`, at any key since K50 (`comp_run_n2_softDrop`)
      simp only [SoftChainOk2] at h
      obtain ⟨hok, hdn, hp, hq, hform⟩ := h
      obtain ⟨P, Q⟩ := parts hp hq
      have emod : ∀ gs, runLCS2 (S := CSet) (Map := TreapMap mugF) env snd msup (Nomm.n2 p q (some (b, key))) goal region gs
          = callLS env (runLCS2 env snd msup p) (runLCS2 env snd msup q) p q (some (b, key)) msup goal region gs :=
        fun gs => by simp only [runLCS2]
      refine ⟨fun gs hi => ?_, fun gs nex gs1 hi h => res_callLS (rp := runLCS2 env snd msup p)
        (rq := runLCS2 env snd msup q) (fun g s s' n hi e => P.res g s n s' hi e)
        (fun _ g s s' n hi e => Q.res g s n s' hi e) hi ((emod gs) ▸ h)⟩
      obtain ⟨hcd, hrin, nb, hnb, hx⟩ := hok
      rintro x mono sup hs ⟨hE, rfl, rfl⟩
      cases hdr : crdDrop (env.pure b) goal with
      | false =>
        obtain ⟨x0, hy0, hs0, hn⟩ := hx x hE
        rw [emod gs]
        exact comp_run_n2_softPart (yOkM_S (hYS msup)) h7 hcode env msup p q _ _ region P (fun _ => Q) b key hcd nb
          goal gs hi hdr hrin hnb x x0 ⟨hE, rfl, rfl⟩ hy0 (hs0.trans hs) hn
      | true =>
        cases goal with
        | done => simp [crdDrop] at hdr
        | pick z o => simp [crdDrop] at hdr
        | next laz th =>
          simp only [crdDrop, Bool.and_eq_true] at hdr
          obtain ⟨rfl, f, rfl⟩ := hform (Or.inr hdr.1)
          rw [runLCS2_softTail_eq]
          exact comp_run_n2_softDrop h7 hcode env snd msup f (pastAt_nd h7 hcode env.cod trivial) b key hcd laz th region gs
            hdr.1 hdr.2 (hYS msup).refl (hYS msup).trans x hs

end Compiler
end Formalization

#check @Formalization.Compiler.noAx0_safe
#check @Formalization.Compiler.noAx0_softChain
#check @Formalization.Compiler.callCode_softChain
#check @Formalization.Compiler.runLCS2_ind
#check @Formalization.Compiler.softChain_ind
#check @Formalization.Compiler.res_ckFrom
#print axioms Formalization.Compiler.res_ckFrom
#print axioms Formalization.Compiler.softChain_ind
#check @Formalization.Compiler.comp_run_softChain2
#print axioms Formalization.Compiler.noAx0_softChain
#print axioms Formalization.Compiler.comp_run_softChain2
#print axioms Formalization.Compiler.runLCS2_ind
