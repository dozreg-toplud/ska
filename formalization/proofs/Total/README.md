# Total: the compiler returns

Directory: `proofs/Total/` (212 Lean files, 14 of them in `OptCarry/`). All paths below are relative to
`formalization/`. The Hoon is `desk/lib/nock-compilation.hoon` as it stands in the same tree as this
document (10,607 lines), and "line N" means a line of that file. The line numbers were moved by a script when the file last
changed.

This document is a proof sketch. The summary is enough for a first reading, and the numbered sections
are a reference.

## Summary

**What is proved.** Three things, all about the model function of `+poke`.

1. A `[%full sub fol]` poke on a formula that is a cell returns, from every state that the compiler can
   reach. A `[%dire b mono]` poke returns at every bell that has code, in either mode. "Returns" means
   that no arm on the way crashes and that every loop on the way ends.
2. The state after a poke is again a state from which the next poke returns, and the need that a `%dire`
   answers with for a bell never changes afterwards.
3. Every straight in `nary.cache` and `mono.cache` has the input invariant of `+optimize` (single
   assignment, reads behind writes, jumps that pass as many arguments as the target takes).
   `proofs/Sound/Optimizer` needs it to prove that the passes keep the code.

The directory `proofs/Sound` proves that an answer of the compiler is right when there is one. This
directory proves that there is one.

**The main theorem** (`DirePoke.lean`):

    theorem fullAnswersI (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
        (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
        (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) :
        FullAnswers (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (InvXD (M := M) (H := H) lib RGN)

where (`proofs/Sound/Interpreter/Contract.lean`)

    def FullAnswers (poke : σ → Ovum → Option (Prod Map × σ)) (InvC : σ → Prop) : Prop :=
      ∀ st s f₁ f₂, InvC st → ∃ r, poke st (Ovum.full s (C f₁ f₂)) = some r

In words: `pokeSF (armsI ..) (optArm passesH)` is the model function of `+poke`. It returns an `Option`,
and `none` stands for a crash or for a loop that does not end. `InvXD lib RGN` is the invariant of the
state that this directory carries. The theorem says that from every state with the invariant, the poke
on every subject `s` and every formula `[f₁ f₂]` gives `some r`.

The premises: `hhe` and `hrf` fix two parameters of the model function (which model of `+he:so` and of
`+register-fast` it uses), and the final theorem takes the poke at those. `hW` is the fact about the
shape of the code of `+run` at `mono` `&`, and `hsoft` says that `+soft-done` returns. Both are theorems
(`walkPre_of_rest` with `walkGivesOptimizerInputMono` here, `softRetX_all` of
`proofs/Sound/Compile/FinGapJ.lean`), so nothing is left of them at the final theorem. The proof of
`fullAnswersI` is one line: it is `fullAnswersN` of `FastPoke.lean` at the part `InvXO` of the
invariant (section 8.2).

**How it is proved.** By following the Hoon of the `%full` branch of `+poke` (line 10167) arm by arm:
`+ska-poke` returns, then `+scc-of`, then `+compiled-mono`, which is `+compile-unary`, which is
`+compile-scc-in` for the callees and `+run`, `+kerf`, `+to-straight` for the function itself, then
`+optimize`. For each arm there is a theorem "it returns, and what it returns has the property that the
next arm needs". For each loop there is a measure that goes down.

**Where to start reading.** Section 1 below for the three words. Then `RetBody.lean` (50 lines, the
statement that `+run` returns) and the head of `SweepEnds.lean` (the measure of the sweep loop, in
prose). Then `DirePoke.lean` for the invariant and the main theorem.

## 1. Three words

1. **Returns.** A model function of an arm has the type "state to `Option` of a result and a state".
   `Ret m s Q` (`Ret.lean`) says that the step `m` returns from the state `s` with a result and a state
   that satisfy `Q`:

        def Ret {σ α : Type} (m : StateT σ Option α) (s : σ) (Q : α → σ → Prop) : Prop :=
          ∃ a s', m s = some (a, s') ∧ Q a s'

   Two such facts chain: if `m` returns with `P`, and `f` returns from every result with `P`, then
   `m` followed by `f` returns (`Ret.bind`). The whole directory is built from this rule. So every
   theorem "the arm returns" also has to say what the arm leaves, and most of the work is in finding a
   property that each arm both needs and keeps.
2. **Fuel.** Lean accepts only functions that it can see terminate. The model of a Hoon loop therefore
   takes a number, the fuel, counts it down at each turn and gives `none` at zero. A theorem that a loop
   ends has the form "at some fuel the model returns", and beside it stands a theorem that more fuel
   does not change the result. For example `sweepLoop_ends` and `sweepLoop_mono` of `SweepEnds.lean`
   for the sweep loop of `+compile-scc-in`. The Hoon has no fuel. The model function of the poke takes
   each fuel past the point where the result stops moving.
3. **The instance.** The model function of `+poke`, `pokeSF A opt` (`PokeFuel.lean`), takes the model
   functions of the arms it calls as a record `A`. `armsI A0 env fold frozen` (`DirePoke.lean`,
   `InstanceX.lean`, `SccArm.lean`) is the record in which every arm that `%full`, `%dire` and `%fast`
   call is the model function written after the Hoon. The files call it the instance. `optArm passesH`
   is `+optimize` with the Hoon's passes.

## 2. The statements that the rest of the proof reads

| statement | in words | file | read by |
|---|---|---|---|
| `fullAnswersI` | a `%full` poke returns from a state with the invariant | `DirePoke.lean` | the assembly, through `fullAnswersM` of `proofs/Sound/Compile/FinInvC.lean` and `fullAnswersJ` of `proofs/Sound/Converse/BwdInvJ.lean` |
| `direAnswersN` | a `%dire` poke at a bell with code returns, in either mode | `DireRet.lean` | `needOf_code` of `proofs/Sound/Compile/FinGhostJ.lean`: every bell with code has a need in the table of needs of the contract |
| `fullKeepsN`, `direKeepsN`, `fastKeepsN` | each poke keeps the invariant | `DireRet.lean` | `pokeKeepsM` of `proofs/Sound/Compile/FinInvC.lean` |
| `needKeepsI` | the needs a `%dire` answers with only grow over a poke | `NeedKeepsI.lean` | `proofs/Sound/Compile` (the half `needOf pk st ≤ needOf pk st'` of `Sound`) |
| `walkGivesOptimizerInput`, `walkGivesOptimizerInputMono` | the code that `+run` returns for a function body has the shape facts | `WalkGivesOptimizerInput.lean` | `proofs/Top`, and everything that takes `WalkPre`, `WalkPreN` |
| `softRetX_of` | `+soft-done` returns at every compile of a member | `SoftRetFold.lean` | `proofs/Sound/Compile` (`softRetX_all`) |
| `finishOpt_of_softPre` | the straight of `member` has the input invariant of `+optimize` | `CoerceMid.lean`, statement `FinishOpt` in `PreOptN.lean` | `proofs/Sound` |
| `asked_has`, `asked_of_node` and the files around them | what a compile asked of the cache (section 4.3) | `BridgeB2.lean` | `proofs/Link` |

That every reached state has the invariant is not a theorem of this directory. It is `reach_inv` of
`proofs/Sound/Interpreter/Statements.lean`, which needs only that the pokes keep the invariant.

A premise of `direAnswersN` would surprise the author of the Hoon: "at a bell with code". A `%dire` at
a bell with no code does not return, because `+compile-unary` reads the code of the bell (line 3526).
The proof never needs such a poke to return, for three reasons.

1. The contract (`proofs/Sound/Interpreter/Contract.lean`) asks the oracle to answer a call only where
   the table of needs has an entry for the callee (`argsFor (ν st) b m s = some vals` in `OracleFwdAt`).
   The table is `needOf poke st`, which is defined as the need of the answer of a `%dire`. So it has an
   entry exactly where the `%dire` returns with code.
2. A frame `[%meaf a v]` that `+eval-mook` renders by calling the bell `a` comes from the tone of
   `+eval-top`. The relation between that tone and the tone of `+mink` (`FrameRel`, case `meaf`) carries
   the fact that the table of needs has an entry for `a`. For example the proof of `evalRend_fwd`
   (`Statements.lean`) reads this entry and gets the answer of the call from `interp_fwd_at`.
3. A tone made by hand could name any bell in a `%meaf` frame. The four final statements do not speak
   of such a tone: they render the tone that `+eval-top` returned. The set of reached states does allow
   a run of `+eval-mook` on any tone (`ReachI`, case `mook`), but a run counts as a step only when it
   returned, and then every poke that it issued returned and kept the invariant.

## 3. `+run` returns

### 3.1 The statement (`RetBody.lean`)

    theorem runBody_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd)
        {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) :
        ∃ r s', runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
          RunPost (GenSf.ofGen gen0) CGoalL.done r s'

Read aloud: `+run` with `mono` `|`, toward `%done`, from the bunt of `line-short`, returns on the nomm
`nm`, and what it returns has `RunPost`. The premises are about the nomm and the sample of `+comp` only.
Each holds on real code for a reason that can be said in a line.

1. `Called env nm`: the callee of every direct call has a need that is a normal shape with no `%lax`,
   and so has the arm of every `%mean` without a constant. `+callee-need` (line 4661) answers for every
   bell of the code table, and a need of a compiled function has that form (lines 2915 to 2917 and the
   checks `%lax-in-a-shape`, line 3877 and below).
2. `Hinted env.cod nm`: `+hinted` does not crash on the nomm or on a part of it. It could crash only at
   `pure:(~(got by cod) b)` of a direct callee, and a direct callee has code.
3. `Axis10 nm`: no `%10` of the nomm has the axis 0. The comment of `+$  nomm` says so, and the analysis
   never writes one.
4. `SndOK` and `SofOK`. `SndOK` says that `+sound` holds at a need `%none`, `%this` or `%lax`. `SofOK`
   is about the test that makes a direct call soft (line 4107): the test says yes only where
   `+cell-sound` fails on the callee's need and on the sock `a` that the analysis wrote into the info
   of the `%2`. For example a callee that needs `[%this %this]` under a sock whose cape is `|` gets a
   soft call, because nothing says that the argument is a cell. They are proved of the model functions
   (`sofOK_envOf` of `DrvFinal.lean`, `sndOK_sndOf`), and `runBody_ret_inst` is the theorem without
   `SndOK`.

`finalStatics` (`DrvFinal.lean`) proves the first three at every final compile of a member that the
driver makes, from the facts about the code table (`TabOK`), about the members of the SCC (`Members`)
and about the needs of the callees outside it (`OrderOK`).

`RetMono.lean` has the same theorem for `mono` `&` (`runBodyM_ret`).

### 3.2 The induction

The proof is an induction on the nomm (`RetInd.lean`, statement in `RetRun.lean`). What it carries is a
bundle of clauses on the goal and on the state (`RetGoal.lean`, `RunPost`). For example: every label is
below `bo-gen` and every register below `re-gen`, the target of the goal is a block that exists, and the
need of the goal has the five properties that `+copy` wants of its two arguments (`Tidy.lean`). The last
one is where an arm of `+run` could crash: `+copy`, `+split`, `+into` and `+lerf` have `?>` and `!!` on
needs of an unexpected form, and the clauses say that the form is the expected one.

| arm or case | file |
|---|---|
| the frame, `+emit`, `+from` | `Ret.lean`, `RetFrom.lean`, `RetLeaf.lean` |
| `+kern-need`, `+kern`, `+kerf` | `RetKern.lean`, `RetKerf.lean` |
| `+copy` | `RetCopy.lean` |
| `+split`, `+into` | `RetSplit.lean`, `RetInto.lean` |
| `[p q]`, `%7`, `%3`, `%4`, `%5`, `+collapse-lazy-atom` | `RetCons.lean`, `RetCollapse.lean` |
| `%6`: `+fork-sure`, `+sect`, `+lerf`, `+meet`, `+meet-lax`, `+lax-ord` | `RetSix.lean`, `RetFork.lean`, `RetLerf.lean`, `RetMeet.lean`, `LaxOrd.lean` |
| `%2` direct, `+soft-new`, `+soft-bond`, `%mean` | `RetCall.lean` |
| `%10`, `%11`, `%12`, `+past`, `+past-if`, `+lazy-bound` | `RetTen.lean`, `RetHint.lean`, `RetPast.lean` |
| the arms that read `sofp.gen` (`+soft-from`, `+mede`) | `RetSoftLeaf.lean`, `RetSoftMede.lean`, `LiftS.lean` |

### 3.3 `+run-shape` returns

`ShapeRun.lean` is the same induction for `+run-shape`, the arm that the sweeps use ("no code, just
shape"). `MsgKept.lean` proves that `+msg-need-ord-kept` and `+meet-sure` only go down in an order on
shapes, which the measure of section 4.2 uses.

## 4. `member`, `finish` and the loops of `+compile-scc-in`

### 4.1 The steps behind `+run`

| step | what is proved | files |
|---|---|---|
| `+collapse-shape`, `+shape-collapse`, `+inter2-collapse` | it returns. The loop of `+inter2-collapse` ends by a rank that `+uni-need-ord` raises. The collapsed shape is above every entry of the lazy need | `ColShape.lean`, `ColFix.lean`, `ColRank.lean`, `ColCover.lean`, `ColLook.lean`, `ColTree.lean` |
| `+bake-need`, `+sure-of` | return | `ColBake.lean`, `BakeMid.lean` |
| `+coerce-lazy` | returns | `ColCoerce.lean`, `ColMember.lean`, and `proofs/Sound/Compile/FinTries.lean` |
| `+soft-done` | returns at every recorded call (`SoftRetX`) | section 5 |
| `+coerce-soft` at a pessimized shape | returns | `FinPes.lean`, `PesNorm.lean`, `PesShape.lean`, `ColPes.lean` |
| `+to-straight`, `+chase` | return. `+chase` ends because the blocks have a rank that falls along every jump (the clause `acyc` of `StOK` in `proofs/Sound/Run`) | `FinStraight.lean`, `StraightMap.lean`, `FinChase.lean` |
| `member` and `finish` as a whole | `memberDone_ret` | `ColDone.lean` |
| `+inlined`, `+mean-konst` | return on a bell of the code table. `+mean-konst` runs `+eval-finalized`, which folds the product of a `%6` and of a `%10` with `+fold-dark`, and `+fold-dark` crashes on a cell cape over an atom. So the theorem takes that the sock of the bell has no such part (`WellFormed`, the clause `wf` of `TabOK`), and proves that every product of `+eval-finalized` has none either (`efGo_wf`) | `Inlined.lean`, `InlCache.lean`, `KonstRet.lean` |

### 4.2 The sweep loop ends (`SweepEnds.lean`)

The loop is lines 3813 to 3849. The theorem:

    theorem sweepLoop_ends {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
        (hret : MemberRet T scc order top c0) (st : Drv.Tick) (x : Drv.SwSt) (ha : st.any = false)
        (hi : SwInv c0 (st, x)) : ∃ fuel, (Drv.sweepLoop T scc order top fuel st x).isSome = true

Read aloud: if every compile of a member that the loop makes returns (`MemberRet`, from section 3.3),
then from every state of the loop that has the loop's invariant `SwInv` and whose flag `any` is unset,
the loop returns at some fuel. The state that the Hoon starts the loop in (line 3810, `[| 0 0 ~ ~]`
with an empty `map-local`) is such a state.

The measure has six parts, each a sum over the members, compared lexicographically:

1. the members with no shape in `map-local` yet,
2. the size of the shapes in `map-local` (a shape only loses parts),
3. the members with no entry in `sure.cache`,
4. the members whose next compile takes what the member reads first thing as it finds it,
5. the size of the entries of `sure.cache` (what is read first thing only shrinks while no shape moves),
6. the dirty members.

Every compile of a dirty member makes the measure strictly smaller (`dirty_lt`), and a sweep with no
dirty member ends the loop. The proof of `sweepLoop_ends` is a well-founded induction on the measure: one
sweep either leaves the state as it was, and then the loop returns at once, or it makes the measure
smaller, and then the induction hypothesis gives the fuel for the rest.

### 4.3 The driver and the SCCs

1. `+scc-of` gives the SCC of its bell in the call graph and writes it to `sccs.cache`
   (`SccOfSpec.lean`, `Scc.lean`, with `proofs/Sound/Analysis/Tarjan*.lean`). `Order.lean`: the DFS
   postorder of the members returns.
2. `+compile-scc-in` and `+compile-unary` return: `DrvStatic.lean`, `DrvFinal.lean`
   (`compileScc_ret`, `compileUnary_ret`), `SccArm.lean`, `UnaryRet.lean`, `UnaryStable.lean`.
3. The model compiles the SCCs of a plan callees first and then keeps what was asked (`demandRun`,
   `wanted`, `pruneC` of `Demand.lean`), where the Hoon compiles a callee when `+callee-need` first asks
   for it (`+callee-compiled`, line 4676). The files `Plan.lean`, `PlanInv.lean`, `Demand.lean`,
   `DemBridge.lean`, `DemBridgeU.lean`, `DemKeep.lean`, `BridgeB1.lean`, `BridgeB2.lean`, `BridgeU.lean`,
   `BridgeInst.lean` relate the two. The key fact is that a compile asks the need of a bell `k` exactly
   when the same compile, in the same cache without the straight of `k`, does not return (`askedScc` of
   `Demand.lean`, `asked_has` and `asked_of_node` of `BridgeB2.lean`). It rests on the driver being
   monotone in the cache (`DrvMono.lean`, `DrvMonoA.lean`, `WalkMono.lean`). No single theorem here says
   that the model's cache is the cache of a compile on demand. `proofs/Link` proves the agreement of the
   Nock with the model at this point itself and reads the lemmas of these files for it (for example
   `proofs/Link/Mono/UnaryCtx.lean` and `proofs/Link/Mono/DemUWalk.lean`, which `proofs/Link/Mono/Cut.lean`
   imports).

## 5. `+soft-done` returns, and the shape of the code behind it

`+soft-done` is a fold of `+soft-emit` over the recorded soft calls (`SoftFold.lean`). One `+soft-emit`
has `?>` and `~|` checks on the recorded call, for example that the block `plain` of the call holds
exactly the call op. So the proof needs a property of each recorded call that holds when `+run` returns
and that one `+soft-emit` of another call does not break (`RetPre`, `SoftRetFold.lean`).

The same files prove the facts about the shape of the code after each `+soft-emit`, because the
optimizer's input invariant has to hold of the blocks that `+soft-emit` writes too. One `+soft-emit`,
by the kind of the call: `SoftStepNoTry.lean`, `SoftStepCall.lean`, `SoftStepTail.lean`,
`SoftStepMean.lean`, `SoftStepCut.lean`, `SoftStepCases.lean`, `SoftStepTries.lean`.

Those proofs speak of single assignment along paths, and the blocks of one `+soft-emit` form a small
graph with a cold exit and a join. The files `G*.lean` (`GExt.lean`, `GFree.lean`, `GFlag.lean`,
`GMerge.lean`, `GSwap.lean`, `GAvail.lean`) prove once what happens to the path facts when blocks are
added to a graph, when a chain with a cold exit is put behind a block, and when the ops at the end of a
block are exchanged. `Reg.lean` and the files `*Reg.lean` describe the blocks that an arm emits as a
*region*: a set of new blocks with one way in.

## 6. From the shape facts to the input invariant of `+optimize`

The record `PreOptN nex s` (`PreOptN.lean`) and `PreOpt nex s` (`PreOpt.lean`) list what `+run` leaves:
the parameters of a block are distinct, a jump passes as many arguments as its target has parameters, a
proxy register is only read, and single assignment along paths on the view of the open code. Section 8
of the sketch of `proofs/Sound/Run` explains the fields and the view.

`WalkGivesOptimizerInput.lean` states that `+run` gives them (quoted in that sketch) and proves it from
the theorems of `proofs/Sound/Run`.

The rest of this part carries the record through the steps behind `+run` to `OptOK` of the straight
(`OptWire.lean`), which is the input invariant of `+optimize`:

| step | files |
|---|---|
| `+kerf` | `KerfOps.lean`, `KerfGraph.lean`, `KerfShape.lean`, `KerfProof.lean`, `PreWire.lean` |
| `+coerce-lazy` | `CoCtx.lean`, `CoDec.lean`, `CoEmit.lean`, `CoInst.lean`, `CoView.lean`, `CoerceMid.lean`, `EntCoerce.lean`, `EntRun.lean` |
| `+soft-done` | section 5, and `TermSoft.lean`, `SoftRum.lean`, `CensusR.lean` |
| `+coerce-soft` | `PesGraph.lean`, `PesMidProof.lean`, `PesReg.lean`, `PesWalk.lean` |
| `+to-straight`, `+chase` | `PreGraph.lean`, `PreStraight.lean`, `TermKerf.lean` |
| all of them | `FinishMid.lean`, `FinishWire.lean`, `CoerceMid.lean` (`finishOpt_of_softPre`), `NaryWire.lean` |

`Term.lean` is the fact that every terminator is well formed (a `%hop` to a block that exists, and so
on), carried the same way.

## 7. `+optimize` returns

`+optimize` loops `+optimize-once` until nothing changes, and `+bb-topo`, `+remove-hops`,
`+remove-empty-middle` and `+switch-chains` have loops of their own. The files `OptFuel.lean`,
`OptHopsT.lean`, `OptInv.lean`, `OptLoop.lean`, `OptMono.lean`, `OptOnce.lean`, `OptN.lean`
prove that each returns on blocks with the input invariant and keeps
it. `OptPassesTot.lean` joins them: `+optimize` with the Hoon's passes returns on a straight with
`OptOK`. `PokeFuel.lean` has `optArm_ret`, the form that the poke uses.

`OptCarry/` proves that `+alias`, `+trim-trace-hints` and `+switch-chains` return; it stands on
`proofs/Sound/Optimizer`. `OptPasses.lean` is the value
`passesH`, the passes of the Hoon's `+optimize`. `OptPick.lean` and `OptPickRoot.lean` are the choice
that `+alias` makes among the registers of a class (the root of the Hoon's set), and `OptKeysT.lean` is
about the keys of the optimizer's maps.

## 8. The pokes and the invariant

### 8.1 The scan

The `%full` branch first runs `+ska-poke`. Its model with the poke's own `+tarjan`, SCC loop and
`+ska-cole-update` is `ScanLoop.lean`. `ScanLoopRet.lean`, `ScanArmRet.lean` and `SccLoopRet.lean` prove
that it returns, from the theorems of `proofs/Sound/Analysis` that the analysis ends. `ScanTab.lean`,
`ScanGrow.lean`, `CodeCellScan.lean` prove what the scan leaves in the code table: a
bell with code calls only bells with code, the flags are those of the whole table, an old bell keeps
its entry, the formula of every bell is a cell, and the sock of every bell with code has no cell cape
over an atom (`scan_wf`, which reads the clause `bellWF` of the invariant of the analysis).

### 8.2 The invariant

`InvXD lib RGN` (`DirePoke.lean`) is built in steps, each a record that adds clauses to the one
before: `InvX` (`InstanceXRet.lean`: the invariant of the analysis, the call graph covers the code
table, the flags, `sccs.cache` holds the real SCCs, the needs of `nary.cache` are normal, `inl.cache`
holds what `+inlined` computes now), then `InvXO` (`OptWire.lean`: every straight of `mono.cache` has
`OptOK`), then `InvXD` (a key of `nary.cache` and of `mono.cache` has code), then `InvXN`
(`DireRet.lean`: every straight of `nary.cache` has `OptOK`). Beside them stands `InvXW`
(`StartWhole.lean`, over `InvXS` of `StartCache.lean`: `nary.cache` holds an SCC wholly or not at all, a
bell with an entry in `sure.cache` has a straight in `nary.cache`, and a straight of `mono.cache` takes
the whole subject in one argument).

Each poke keeps them: `fullKeepsN`, `direKeepsN`, `fastKeepsN` (`DireRet.lean`) for the chain up to
`InvXN`. The `%fast` poke and `+register-fast` are `FastPoke.lean`, `RegFast.lean`, `RegFastRet.lean`,
`RegFastUni.lean`, `RegFastWire.lean`, `ColeMatch.lean`, and `DireReg.lean` (a `%dire` poke does not read
the registrations).

`InterpKeeps.lean` extends this from pokes to the steps of the interpreter (`+eval-top`, `+eval-mook`):
the interpreter changes the compiler's state only by the pokes it issues, so an invariant that the
pokes keep holds at every reached state. The final theorem takes this step from `reach_inv` of
`proofs/Sound/Interpreter/Statements.lean`.

### 8.3 The needs only grow (`NeedKeeps.lean`, `NeedKeepsI.lean`)

    structure NeedKeeps (pk : ..) (gul : Noun := A 0) : Prop where
      dire : ∀ st b m p st', QRet.InvM (gul := gul) libT st → pk st (Ovum.dire b m) = some (p, st') →
        SkaModel.needOf pk st ≤ SkaModel.needOf pk st'
      full : ∀ st s f p st', QRet.InvM (gul := gul) libT st → pk st (Ovum.full s f) = some (p, st') →
        SkaModel.needOf pk st ≤ SkaModel.needOf pk st'

Read aloud: if a `%dire` for the bell `b` would be answered with the need `n` before a poke, it is
answered with `n` after the poke. This is "what is compiled holds" of line 10176.

It is not immediate, because the bell need not be in `nary.cache` before the poke: the statement is
about what a `%dire` WOULD answer. So the proof has to show that compiling the SCC of `b` now and
compiling it after another poke has added code and cache entries give the same need. The files are
`RunAgree.lean`, `TabStable.lean`, `NommGrow.lean`, `StartCache.lean`, `StartWhole.lean`,
`CacheKeep.lean`, `RunFacts.lean`, `SccParts.lean`, `PokeGlue.lean` (a poke as a run of the driver),
and for the table of all straights made (the ghost table of the sketch of `proofs/Sound`, section 6.6)
`GhostKeepsI.lean`.

`CodeClosed.lean`, `StrClosed.lean`, `StrClosedDefs.lean`, `StrClosedGlue.lean`, `DireKeys.lean`: a
straight of the two caches calls only bells that have code.

### 8.4 The files that no table above names

| files | what they hold |
|---|---|
| `SoftChainReg.lean`, `SoftColdReg.lean`, `SoftFlagReg.lean`, `SoftWalkReg.lean`, `MeanColdReg.lean`, `GExtReg.lean`, `GFreeReg.lean` | the blocks that one `+soft-emit` writes, each group as a region (section 5) |
| `MeanGraph.lean`, `MeanOpen.lean`, `NedPar.lean` | the step of `+soft-emit` for a deferred `%mean`: its text behind `+soft-cons`, and the path facts of its flag path |
| `SoftConsCold.lean`, `SoftCutStatic.lean`, `SoftRe.lean`, `MergeMid.lean`, `FreeMid.lean`, `GAvStep.lean` | static facts of `+soft-cons` and `+soft-cut`, `re-gen` through `+soft-done`, and the shape facts behind the merge block and the free path of a call |
| `EntCopy.lean`, `FinKeep.lean`, `TermHop.lean` | section 6: the block that `+copy` hands back is no target of a jump, and steps that keep every terminator |
| `UnaryDone.lean`, `ScanUnary.lean`, `MonoThis.lean` | `+compile-unary`: its model returns, also on the table that the scan leaves, and its straight takes the whole subject |
| `Instance.lean`, `Glue.lean` | the instance of section 1 at an earlier model of the poke, of which the later files still read parts |
| `DirePes.lean`, `ExecCong.lean`, `GhostRun.lean` | what is left of earlier forms of statements above: one or two declarations each (`finishOpt_of_two`, `poleCall` and `finCall`, `gneed` and `NeedSame`), which later files read |

## 9. A reading order

1. `Ret.lean` to the end of the section "The frame" (`Ret`, `Ret.bind`).
2. `RetBody.lean` whole, then `RetLeaf.lean` (the two cases of `$` without a recursive call) and
   `RetCons.lean`.
3. The head of `SweepEnds.lean`, then `sweepLoop_ends`.
4. The head of `Demand.lean` for the compile on demand.
5. `PreOpt.lean` and `PreOptN.lean` (the records), `WalkGivesOptimizerInput.lean`.
6. `InstanceXRet.lean` (`InvX`), `DirePoke.lean`, `DireRet.lean` for the pokes.
7. `NeedKeeps.lean` for the statement of section 8.3.

## 10. What was checked and what was not

A second pass compared every quoted statement with its source and checked every name against the list
of declarations that the proof of the final theorem reaches. Names that it does not reach were taken
out of this sketch. After that, the declarations that the final theorem does not use were deleted from
the Lean files, and a third pass looked up every path and every name in backquotes of this sketch in
the tree that was left. Every file of the directory is named in this sketch, and the file counts are
counts of that tree. The third pass was a search by name and did not read the sections again.

1. Section 2, the question of a `%dire` at a bell with no code and of a `%meaf` frame: settled by
   reading `needOf`, `argsFor`, `OracleFwdAt`, the case `meaf` of `FrameRel`, `evalRend`, `ReachI`, the
   proof of `needOf_code` and the case `meaf` of the proof of `evalRend_fwd`. Not traced: the proof that
   the code which pushes a `%meaf` frame establishes the case `meaf` of `FrameRel` (it is inside the
   proof of the contract of a cache entry, `proofs/Sound/Converse/BwdStandRel.lean` and
   `BwdToneFin.lean`).
2. Section 3.1: the statement of `finalStatics` was read, its proof was not. The reasons why each
   premise holds on real code are from the doc comments of `Called`, `Hinted`, `Axis10` and from the
   Hoon lines, which were compared with the Hoon.
3. Section 4.2: the six parts of the measure were compared with the definitions `m1` to `m6`, `meas`
   and `lt6`, and the proof of `sweepLoop_ends` was read. The proof of `dirty_lt` was not.
4. Section 4.3, item 3: that `proofs/Link` reads the lemmas of the `Bridge` files comes from a search
   for `asked_has` and `asked_of_node` in `proofs/Link` (nine files use them). The link proof itself was
   not read.
5. Section 8.2: the fields of `InvX`, `InvXO`, `InvXD`, `InvXN`, `InvXW` were read. The proofs that the
   pokes keep them were not.
6. No other proof of this directory was read through. The accounts of sections 3.2, 3.3, 4.1, 5, 6 and
   7 come from the prose at the heads of the files, and the tables list files by their titles.
7. The table of section 8.4 places the files by their titles only.
8. The heads of several files still describe an earlier state of the work. Where a head and this sketch
   differ, the theorems named here decide.
