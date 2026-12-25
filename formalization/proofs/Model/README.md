# Model: the arms of the compiler as Lean functions

Directory: `proofs/Model/` (63 Lean files, about 10,000 lines). All paths below are relative to
`formalization/`. The Hoon is `desk/lib/nock-compilation.hoon` as it stands in the same tree as this
document (10,606 lines), and "line N" means a line of that file. The line numbers were moved by a script when the file last
changed.

This directory holds definitions and almost no proofs. This document says what the definitions are for,
shows one arm next to its definition, and says where the other definitions of the same kind sit.

## Summary

**What a model function is.** For an arm of the compiler, the model function is a Lean function written
by hand after the Hoon of the arm, on Lean types written after the Hoon types. For example `fromSure`
(`Ska/CompModel.lean`) is written after `+from-sure` (line 6454), and `Need` after `+$  need`.

**What it is for.** The final theorem speaks of the Nock in the pill and of nothing else. A model
function is the middle of a proof in two halves.

1. `proofs/Link` proves, arm by arm, that the pill's Nock of the arm computes the model function. Such
   a theorem is called a link. Section 3 quotes the link of `+from-sure`.
2. `proofs/Sound` and `proofs/Total` prove what the model functions do: that the code they emit is
   right, and that they return.

So a model function is never trusted. If one were written wrongly, its link would not be provable. The
only definitions that the final theorem rests on are those of `core/`.

**The main definition** of this directory is the model function of `$` of `+run`. It is `runLCS2`
(`Ska/SccLoopSoft2.lean`) for `mono` `|` and `runLCHR` (`Ska/CompRingRunH.lean`) for `mono` `&`, and
`proofs/Sound/Run/LawRun.lean` gives the two one name, `runModel`.

**Where to start reading.** Section 2 below, then `Ska/Types.lean` (the types of the IR) and
`Ska/CompModel.lean` (needs, `gen`, the small arms of `+comp`).

## 1. The conventions

1. **A crash is `none`.** A model function returns an `Option`. Where the Hoon crashes (`!!`, `?>`,
   `?<`, a `got` on a missing key) the model function gives `none`. A model function does not say WHY
   the Hoon crashed, and the traces of `~|` and `~_` are not modelled.
2. **`gen` is threaded by a state type.** The arms of the door `+comp` that return `[x gen]` have the
   type `CM Map α` (`Ska/CompModel.lean`), which is "a function from a `Gen` to an `Option` of a result
   and a `Gen`". Lean's `do` notation writes such functions step by step, as `=^` does. For example:

        def emit (b : Blob) : CM Map Nat := do
          let o ← oo
          emir o b
          pure o

   is `+emit` (line 6447): `=^  o  gen  oo`, then `[o (emir o blob)]`. `Gen` has the fields `re`, `bo`,
   `id`, `drop` (for `?=(%drop mode.gen)`), `blocks`, `tags`, `cond`. `CMS` and `GenSf`
   (`Ska/CollapseSpecSoft.lean`) add the two maps `soft` and `sofp` of the soft calls.
3. **Atoms of every aura are `Nat`.** A register `@uvre`, a label `@uwoo` and an identifier `@uxid` are
   plain numbers.
4. **A trap loop is a recursive function.** Lean accepts a recursive function only with a proof that it
   terminates. Where the recursion is on a part of the argument Lean finds the proof itself. Where it is
   not, the definition gives the measure (`termination_by axe` below) or takes a fuel, a number that
   counts the turns down and gives `none` at zero.
5. **Sets and maps are abstract.** A `(set @)` is any type `S` with the operations of the class
   `HoonSet` (`toList`, `put`, `uni`, `isEmpty` and their laws), and a `(map @ T)` is any `Map T` with
   the class `HoonMap` (`get`, `put`, `empty`). Many theorems of `proofs/Sound` are stated for every such type.
   The links use the instances on treaps (`Hoon/TreapMap.lean`, `Hoon/CompSetTreapKeys.lean`), whose
   nouns are the nouns of `+by` and `+in`.
6. **Jet hints and prints are dropped.** `~%`, `~/` and the `print-comp` calls have no counterpart.

The noun that the Hoon holds for a Lean value is given by an encoder, a function from the Lean type to
`Noun`. For example `needNoun : Need → Noun` and `sureNoun`. The encoders are in `proofs/Link`, because
only the links read them.

## 2. One arm side by side: `+from-sure`

The Hoon (lines 6454 to 6470):

    ++  from-sure
      ~%  %comp-from-sure  ..ride  ~
      |=  [axe=@ sur=sure]
      ^-  sure
      ?<  =(0 axe)
      ?:  ?=(%none -.ned.sur)
        :-  [%none ~]
        ?<  =(1 axe)
        ?:  =(~ lok.sur)  [axe ~ ~]
        (~(run in lok.sur) |=(x=@ (peg axe x)))
      :_  (~(run in lok.sur) |=(x=@ (peg axe x)))
      |-  ^-  need
      ?:  =(1 axe)  ned.sur
      ?-  (cap axe)
        %2  [$(axe (mas axe)) none+~]
        %3  [none+~ $(axe (mas axe))]
      ==

The types (`Ska/CompModel.lean`):

    inductive Need where
      | pair (p q : Need)
      | both (r : Nat) (h t : Need)
      | this (r : Nat)
      | none
      | lax (g r : Nat) (h t : Need)

    structure Sure (S : Type) where
      ned : Need
      lok : S

The model function (`Ska/CompModel.lean`):

    def fromPath (ned : Need) (axe : Nat) : Need :=
      if _h : axe ≤ 1 then ned
      else if cap axe = 2 then Need.pair (fromPath ned (mas axe)) Need.none
      else Need.pair Need.none (fromPath ned (mas axe))
    termination_by axe
    decreasing_by all_goals exact mas_lt axe (by omega)

    def fromSure (axe : Nat) (sur : Sure S) : Option (Sure S) :=
      if axe = 0 then Option.none else
      if 0 ∈ HoonSet.toList sur.lok then Option.none else
      if sur.ned = Need.none then
        if axe = 1 then Option.none else
        some ⟨Need.none, if HoonSet.isEmpty sur.lok then setOne axe else setRun (Hoon.pegF axe) sur.lok⟩
      else some ⟨fromPath sur.ned axe, setRun (Hoon.pegF axe) sur.lok⟩

How the two correspond.

1. `?<  =(0 axe)` is `if axe = 0 then Option.none`, and `?<  =(1 axe)` is `if axe = 1 then Option.none`.
2. The trap `|-` at the end of the Hoon is the separate function `fromPath`. Its two lines
   `termination_by axe` and `decreasing_by ..` are the proof that it ends: each turn replaces `axe` by
   `(mas axe)`, which is smaller (`mas_lt`).
3. `[axe ~ ~]`, the set with the one element `axe`, is `setOne axe`. `(~(run in lok.sur) ..)` is
   `setRun`. `peg` is `Hoon.pegF` (`Hoon/Axis.lean`), `cap` and `mas` are in `Ska/Sock.lean`.
4. The second line of the model, `if 0 ∈ HoonSet.toList sur.lok then Option.none`, has no line of its
   own in the Hoon. It is the crash inside `peg`: `(peg axe 0)` does not return, because `+peg` has
   `?<  =(0 b)`. The Hoon runs `peg` over the looks in two of its three branches, and in the third
   (`=(~ lok.sur)`) the set is empty and has no look 0. So one test in front gives `none` exactly where
   the Hoon crashes. This is typical: a model function has to give `none` on every input on which the
   Hoon crashes, crashes inside library arms included, or its link is false.

## 3. What ties a model function to the pill

The link of this arm (`proofs/Link/Run/FromSure.lean`):

    theorem from_sure_gate (lib : Lib) (hc : slot? 1048575 ctx = some layer2) (axe : Nat) (sur : Sure LS)
        (h0 : ∀ y ∈ HoonSet.toList sur.lok, y ≠ 0) :
        nock (C comp.from_sure.battery (C (C (A axe) (sureNoun sur)) ctx)) comp.from_sure.battery
          = (fromSure axe sur).map sureNoun

Read aloud: `comp.from_sure.battery` is the battery of the gate `+from-sure` as it stands in the pill.
Run Nock on the core `[battery [axe sur] ctx]`, where the sample is the encoded `axe` and `sur` and the
context `ctx` holds the standard library at the expected axis (`hc`). The result is the encoded result
of `fromSure axe sur`, and Nock crashes exactly when `fromSure` gives `none`. `nock` is the Nock
interpreter of `proofs/Nock`, and `C`, `A` build a cell and an atom.

`LS` is the instance of `HoonSet` on treaps. The premise `h0` (no look is 0) costs nothing where the
link is used: where `fromSure` returns, no look is 0 (`fromSure_nz`, same file), and where it does not
return the second line of the model already says `none`.

## 4. What is in the directory

### 4.1 `Ska/`: the compiler (46 files)

| Hoon | Lean | file |
|---|---|---|
| `+$  cape`, `sock`, `bell`, `need-ordered`, `pole`, `termin`, `blob`, a jump | `Cape`, `Sock`, `Bell`, `NeedOrd`, `Pole`, `Termin`, `Blob`, `Jmp`, the class `HoonMap` | `Types.lean` (`Straight` is in `proofs/Sound/Interpreter/Types.lean`) |
| `+$  nomm` | `Nomm` | `NommSem.lean` |
| `+$  need`, `sure`, `gen` of `+comp` | `Need`, `Sure`, `Gen`, the class `HoonSet` | `CompModel.lean` |
| `+$  need-lazy`, `lazy-ent` | `Lazy`, `LazyEnt` | `CompLazy.lean` |
| `+$  goal`, `next` | `CGoalL`, `NextL` | `CompLazyRun.lean` |
| `+$  soft-call`, `soft-part` | `SoftCall`, `SoftPart`, `GenSf` | `CollapseSpecSoft.lean` |
| `+re`, `+oo`, `+emir`, `+emit`, `+add-ops`, `+from-sure`, `+must`, `+must-at`, `+split-need` | `re`, `oo`, `emir`, `emit`, `addOps`, `fromSure`, `must`, `mustAt`, `splitNeed` | `CompModel.lean` |
| `+from`, `+copy-lazy`, the loops of `+split` and `+into` over the entries of a lazy need | `fromL`, `copyLazyL`, `splitLoop`, `intoLoopL`, `walkLazy` | `CompLazyArms.lean` |
| `+split`, `+into`, `+copy`, `+past`, `+lazy-bound`, `+mede`, `+collapse-lazy-atom`, `+kern`, `+kerf` | `splitL`, `intoL`, `copyL`, `pastL`, `lazyBound`, `medeL`, `collapseLazyAtomL`, `kern`, `kerf` | `CompLazyRun.lean`, `MedeSpec.lean` |
| `+lax-ord`, `+lay-of`, `+look-ord`, `+uni-need-ord` | `laxOrd` (with `laxSh`, `laxSt`, `laxWhole`), `layOf`, `lookOrd`, `uniOrd` | `CompTop.lean` |
| what the case `%2` of `$` reads of the sample of `+comp` | `CallEnv`, `memoNeed`, `callOp` | `CompCall.lean`, `CompRingCall.lean`, `CompDirectM.lean` |
| `+sound`, `+sound-far`, `+cell-sound`, `+need-soft`, the test that makes a call soft (`sof` at the case `%2` of `+run`) | `soundFar`, `sndOf`, `cellSound`, `needSoft`, and the test `sofTestS` of the driver | `SoundFar.lean`, `SofModel.lean`, and `proofs/Sound/Compile/FinEnvDef.lean` for `sofTestS` |
| `$` of `+run`, `mono` `&` | `runLCHR` | `CompRunLC.lean`, `CompRunLCH.lean`, `CompRingRunH.lean` |
| `$` of `+run`, `mono` `\|` | `runLCS2` | `SccLoopSoft.lean`, `SccLoopSoft2.lean` |
| `+soft-new`, `+soft-bond` and the arms on soft labels | `softNew`, `softBond`, `softFromEnt` | `CollapseSpecSoft.lean`, `SccLoopSoft.lean` |
| `+soft-emit`, `+soft-cut`, `+soft-try`, `+soft-done` | `softEmitMean`, `softCutM`, `softTry`, `softDone` | `SccLoopSoftTry.lean`, `SccLoopSoftFin.lean` |
| `+run-shape` and its arms on shapes | `Laze`, `GoalS`, the state type `SM` | `RunShape.lean` |
| `+collapse-shape`, `+msg-need-ord-kept`, `+meet-sure` | `msgOrdKept`, `meetSure` | `ShapeCollapse.lean` |
| `+bake-need` | `bakeNeed`, `bakeNeedOrd` | `BakeNeed.lean` |
| `+coerce-lazy`, `+coerce-sure` | `coerceLazyS`, `sureLoopS` | `CoerceLazy.lean` |
| `+coerce-soft`, `+soft-cons` | `coerceSoftM`, `softConsM`, `finPes` | `CoerceSoft.lean`, `CoerceSoftArm.lean` |
| `+to-straight`, `+chase` | `chase`, `rewriteBlob`, `mapBlocks` | `ToStraight.lean`, `CompStraightMap.lean`, `CompUnproxy.lean`, `CompUnproxyTop.lean` |
| `member` and `finish` of `+compile-scc-in` | `memberRes`, `finishS`, `memberDone`, `memberSweep` | `Member.lean`, `MemberSweep.lean` |
| `+safe-fol-fol` | `safeFolFol` | `FolLoop.lean` |

Four groups of files of `Ska/` are not model functions of the compiler. They are the definitions that
the statements are written in.

1. `Mink.lean`: `minkF`, `+mink` with a fuel, and the record `Lib` of what the models take from
   `hoon.hoon` without modelling it.
2. `NommSem.lean` and `NommA.lean`: `nommF`, the reference run of a nomm, and `Annot`, the invariant of
   the analysis. Section 4 of `proofs/Sound/README.md` reads them.
3. `Interp.lean`: `Oracle` and `execPole`, the executor of one op of compiled code (`+eval-pole`).
4. `Contract.lean`: `Fits` and `split`.

Five small files of `Ska/` hold helpers and are in no row above: `Sock.lean` (`cap`, `mas`),
`AxeIn.lean` (`+axe-in-less-cape`, `+axe-in-need`), `CompLeap.lean` (`+need-from`), `CompDirect.lean`
(the class `LibAt` by which a file fixes its library `libT`), `RawInvCLSpec.lean` (`unpM`, the blocks
with every proxy register read as its definition). `Opt.lean` and `OptAliasField.lean` hold the small
readers of the optimizer (`+get-jmps`, `+jmp-regs`, the registers that an op reads and writes).

`FuelSame.lean` is the one file of `Ska/` that is mostly proofs (61 theorems): the fact that a
computation which the compiler drops ends at the same fuel on every subject. The other files of the
directory have a few lemmas at most, and the files of `Hoon/` have the lemmas about maps that section 4.2
names.

### 4.2 `Hoon/`: maps, sets and a few arms of `hoon.hoon` (14 files)

`MapModel.lean`, `Maps.lean`, `Treap.lean`, `DelBy.lean`, `TapBy.lean`, `RepBy.lean`: `+by` on nouns
(`getF`, `putF`, `delF`, the orders `dorF`, `gorF`, `morF`) with the facts that a put and a del keep a
well-formed map. `TreapMap.lean`, `TreapList.lean`, `CompSetTreapKeys.lean`: the same as a Lean type
`TreapMap` with `get`, `put`, `del`, which is the instance of `HoonMap` and `HoonSet` that the links
use. `Mug.lean`, `Muk.lean`: `+mug` and `+muk`, which the orders read. `Axis.lean`, `Bits.lean`:
`+peg` and `+met`. `Canon.lean` is one lemma about the members of a map.

### 4.3 The two single files and `Checks/`

`Spec.lean` and `Fuel.lean`: names for the Nock formulas (`slot`, `quote`, `n2`, `n3`) and `slot?` and
`edit?` of a noun by an axis. `Checks/Ska/RawStGenCheck.lean` holds
the name `TM` of the treap map that the laws are stated at.

## 5. Where the other model functions sit

This directory holds the definitions that the statements of `proofs/Sound/Run` depend on. The model
functions of the other parts of the compiler are next to their proofs.

| part of the Hoon | model functions | where |
|---|---|---|
| the analysis: `+ska-poke`, `fol-loop`, `+analyze`, `+know`, `+bake-graph`, the cores `+so` and `+ca`, `+tarjan` | `skaPokeB`, `tarjanM` and others | `proofs/Sound/Analysis` (`Analysis.lean`, `FolLoop.lean`, `Know.lean`, `Bake.lean`, `BakeGraph.lean`, `Sock.lean`, `Tarjan.lean`, `TarjanSccOf.lean`, `PokeAna.lean`, `PokeBake.lean`) |
| `+compile-scc-in`: the sweeps, the final pass, the cache | the namespace `Drv` (`Drv.compileScc`, `Drv.compileUnary`, `Drv.sweepLoop`) | `proofs/Sound/Compile/FinEnvDef.lean` |
| `+optimize` and its passes | `optimizeF`, `aliasM`, `trimTraceHints`, `trimGuard`, `switchChains` and others | `proofs/Sound/Optimizer` (`OptDriver.lean`, `OptAliasModel.lean`, `OptTrim.lean`, `OptTrimGuard.lean`, `OptSwitch.lean`, `OptHops.lean`, `OptMiddle.lean`, `OptDead.lean`, `OptBranch.lean`, `OptTopo.lean`) |
| `+poke`, `+scc-of`, `+compiled-mono`, `+compiled-nary`, `+register-fast` | `pokeSF`, `armsI`, `sccArmF`, `unaryArmX`, `registerFastN` | `proofs/Total` (`PokeFuel.lean`, `InstanceX.lean`, `ScanLoop.lean`, `SccArm.lean`, `RegFast.lean`) and `proofs/Sound/Analysis/PokeModel.lean` |
| the interpreter: `+eval-top`, `+eval-blob`, `+eval-mook`, and `+mook`, `+mock` | `interp`, `execBlob`, `execEntry`, `evalMook`, `mookF` | `proofs/Sound/Interpreter` (`Interp.lean`, `Mink.lean`) |
| the arms of `hoon.hoon` that the links need | | `proofs/Link/Hoon` |

## 6. What was checked and what was not

1. A second pass compared the quoted Hoon of `+emit` and `+from-sure` with the Hoon, and the quoted
   Lean of `Need`, `Sure`, `emit`, `fromPath`, `fromSure` and `from_sure_gate` with the sources. They
   agree, and the account of section 2 is what the two texts say.
2. The table of section 4.1: every Lean name was found in the file that its row names, every Hoon arm
   and type of the rows exists in the Hoon under that name, and the doc comment of each definition
   names the arm of its row. The text of each model function was not compared with the text of its arm
   line by line, except for `+emit` and `+from-sure`. That comparison is what the links are: a model
   function that differs from its arm has no provable link.
3. The table of section 5: every name was found in the file or directory that its row names. The models
   were not opened.
4. That every model function has a link is the claim of `proofs/Link`, and this sketch does not check
   it. The final theorem `ska_full` has no hypothesis, which could not be so if a model function that
   the proof uses had no link.
5. Some doc comments of the definitions cited a Hoon line that was right for an earlier text of the Hoon.
   When the Hoon last changed, a script moved every cited number by the difference of the two texts,
   and the numbers that were found to be off were corrected by comparing the words of the comment with
   the Hoon. For example the comment of `tagsOnce` in `proofs/Model/Ska/CompLazyArms.lean` cited the
   test `=(~(wyt by index) (lent ents.second))` of `+copy-lazy` 112 lines above its place, and cites
   line 6524 now. A comment that quotes no word of the line it cites could not be compared in this
   way, so a number in such a comment may still be off by a few lines. The arm names are right.
6. After the second pass, the declarations that the final theorem does not use were deleted from the
   Lean files. A third pass then looked up every path and every name in backquotes of this sketch in
   the tree that was left, and the file counts are counts of that tree.
