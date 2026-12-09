import lemmas.Hoon.CueLink
import lemmas.Glue.Wire17
import lemmas.Glue.LeafStable
import lemmas.Ska.BakeTotal
import lemmas.Glue.LibPillFormat
import lemmas.Glue.RefSoft
import lemmas.Glue.UnaryGate8
import lemmas.Glue.PokeOtherFast
import lemmas.Glue.PokeDireReach
import lemmas.Ska.CompEnvCongr
import lemmas.Ska.RunTotalSix

/-!
# The two "it answers" statements of the assembly, derived (track T, 2026-12-01)

The assembly (`gap_of_leaves`, `Assemble16.lean`) needs that two things ANSWER:

* `RootAnswersOnR Ar libP (refS D) I17`: after `+ska-poke` at a reached state, the reference has a
  whole-subject form at the root bell;
* `AnswersOn Ar (refS D) (Rd17 Ar)`: where the reference answers at a reached state and bell, the
  compile step returns.

SINCE G7 (2026-12-01) NEITHER IS A HYPOTHESIS OF `gap17` / `full17`: this file comes BEFORE
`Assemble17.lean`, and `gap17` calls `rootAnswers17` and `answers17_refS` on the three returns
leaves `StraightReturns`, `CalleeNeedsAlloc (UnaryRun Ar)`, `NaryReturns Ar (refS D)` (its
record `ReturnLeaves17`).  Until then they were the record `HaltLeaves16` and the field
`CompLeaves16.answers`, and `full17_root` was `full17` with the first replaced.

Both are used for one thing each: `root` then `answers` at the root give "the `%full` poke
returns" (`fullAnswers_of_cgMPOnR`), and `answers` at every bell gives "the needs the poke answers
with are the reference's" (`needOf_eqOnR`).  Neither statement can be proved of the reference
alone: `refS D` reads the call environment through the PARAMETER `D`, of which the assembly knows
only the one-way link `UnaryEnvIsR` (the gate's `envOf` gives what `D.env` gives).  So here both
are carried to the compile step itself:

* **`sccOfP_total`**: `+scc-of` returns, on every bell, table and `sccs` (the hit, and on a miss
  `sccG_miss_eq` with the image `sccImage`).  No hypothesis.
* **`cuG_run`**: at a key of a `PGood6` state with `jets-hot = ~`, under K's record at that key
  (`GateRestAt`, any `need`, `sure`, `sof`), the gate of `+compile-unary` IS the model run
  `monoRun` of the key's nomm (`finishLUCMR` at a hint-free key, the hinted run through rings
  `finishLUR (runLCHR ..)` at a hinted one), mapped to a result that DECODES (`cuResNoun`).  So
  **`compileUnaryP_isSome`**: the pill's `+compile-unary` returns exactly where the model run does.
* **`UnaryReturns Ar`** (THE LEAF, pill form): `+compile-unary` returns at every key of a `PGood6`
  state with `jets-hot = ~`.  **`MonoRunTotal`** (the same leaf, model form): under K's record the
  model run answers.  `unaryReturns_of`, `monoRunTotal_of`: each gives the other.
* **`rootAnswers17`**: `RootAnswersOnR Ar libP ref I17` from the route, `UnaryAtR Ar ref true` and
  `UnaryReturns Ar` (since T3 `UnaryReturnsOn Ar (UnaryRunAt Ar)`, since N7 `UnaryReturnsOn Ar (UnaryRun Ar)`: at the poke's own bell): `+scc-of` returns, the mid state is `PGood6` (`good6_mid`), the root is a key
  (`mid_key`), `+compile-unary` returns there, and what it returns is the reference's
  (`unaryMid16`).
* **`NaryReturns Ar ref`** (ONE leaf, track I's: the SCC loop's totality): where the reference has
  an n-ary form at a reached state and bell and `nary.cache` has none, `+compile-scc` on the bell's
  SCC returns and its map holds the bell.
* **`answers17`**: the statement of `CompLeaves16.answers` from the route, `UnaryReturns Ar` and
  `NaryReturns Ar ref`, for every reference whose whole-subject forms are at keys (`refS_key`).

## What can make the model run `none`, and what excludes it

`monoRun` is `run` on `%done`, then `+kerf`, then `+to-straight`.  Its `none`s, by cause:

1. a nomm constructor the run has no case for (`%11`, `%12`, `%mean` in `runLCMR`): excluded by the
   choice of the run on `noHint`;
2. `%10` at axis `0` (`intoL`), an indirect or malformed `%2`: excluded by the record's `dir`
   (`DirOk`) / `hint` (`HintOkM`); on the pill `+fol-loop` writes `[%0 0]` for a `%10` at axis `0`
   (`tools/hoon/ten0dump.hoon`);
3. a direct callee with no need (`env.need b = none` in `callDMR` / `callLR`) or no code entry
   (`hinted` in `pastL`, `pure`): excluded by the record's `callees` (`AnyCalleeH`), `table`,
   `means` and `ana` (`CodeAna`) with `CodeClosed` of `PGood6`;
4. the constant trap of a `%mean` with no code entry: the record's `means`;
5. the asserts of the generator itself, which NO existing invariant excludes: `fromL` at an axis
   the lazy need cannot be read at; `collapseLazyAtomL` `none` at `%3` under a need that is not
   none-equivalent (Hoon `?~ a !!`); a `%next` goal with entries where `%4` / `%5` / the branches
   of `%6` ask none (Hoon `?> =(~ args.then.goal)`); `walkLazy` / `addOps` / `proxy` at a block
   that is not there (`copyL`, `splitL`, `medeL`, `kern`); `noSoft` in `kern`; `rewriteInput`,
   `renameBlocks` / `mapBlocks` of `+to-straight`.  This is what `MonoRunTotal` still asks: an
   invariant of `(goal, gen)` kept by every case of the run.

## Since T2 (2026-12-01): the run returns, but for `%6` under `%next`

`monoRun` is ONE run (`monoRun_eq`: `finishLUR (runLCHR env snd true ~)` at every nomm).  The
invariant of cause 5 exists (`Comp.GOK`, `Ska/RunTotalRun.lean`) and every case of the run keeps
it and returns (`Comp.runLCHR_ret`, `Ska/RunTotalCases.lean`) on the class `Comp.RunPre`, given
the case `%6` under `%next`; `+kerf` at the top returns (`Comp.runLCHR_kerfPre`,
`Comp.finishLUR_isSome`).  Causes the map above did not have, all excluded by the invariant or
by `RunPre`: `+need-ord-alloc-regs` on a callee's need with a pair or `%both` of two `[%none ~]`
(`Comp.call_unalloc`; `Comp.OrdAlloc` in `RunPre`), the register asserts of `+kern-need` and
`+mono-try-call`, a look at axis `0` in `+split-sure` / `+into-sure` / `+sure-require-look`, the
merge of `+copy-lazy` at two forks of one yes label.

`MonoRunTotalOn D` (the leaf at the states of `D`) followed after T2 from three leaves:
`SixNextReturns` (the case `%6` under `%next`; since T3 a theorem), `StraightReturns`
(`+to-straight` after `+kerf`), `RecordRunPre D` (K's record gives `RunPre`).  The last cannot be
had at every `PGood6` state: `OrdAlloc` of the callees' needs is a fact of the cache that no field
of the record holds.  So `MonoRunTotal` and `UnaryReturns` are to be asked at reached states
(`MonoRunTotalOn`, `UnaryReturnsOn`, `unaryReturnsOn_of`).

## Since T3 (2026-12-01): `%6` under `%next` returns; one cache invariant; the states

* `SixNextReturns` is a THEOREM (`sixNextReturns`: `Comp.sixT`, `Ska/RunTotalSix.lean`, with phase
  L in `Ska/RunTotalLeap.lean`), so `monoRunTotalOn_of_leaves` takes two leaves.
* `RecordRunPre D` follows (`recordRunPre_of`) from ONE named invariant of the cache,
  **`CalleeNeedsAlloc D`**: every need `+callee-need` hands out for a callee of a key's run is
  `Comp.OrdAlloc`.  The rest of `RunPre` is K's record (`runPre_of_hint`).  Checked on the real
  compiler (`tools/hoon/ordalloc.hoon`: every need of `nary.cache` and `mono.cache` after every
  poke, 341,166 needs).
* `UnaryRun Ar` is the set of pairs (state, key) where a poke runs `+compile-unary` (`UnaryRunAt Ar`,
  the states alone, was the class of `CalleeNeedsAlloc` until N10, 2026-12-04), and
  `rootAnswers17`, `answers17` take `UnaryReturnsOn Ar (UnaryRun Ar)` (N7, 2026-12-04: at the
  bell the poke runs the gate at, where K's record is asked), which `unaryReturnsOn_run` gives from `StraightReturns` and `CalleeNeedsAlloc (UnaryRun
  Ar)`.  So `root` and `answers` ask exactly: `StraightReturns` (since T4 from `RunEnds`, below),
  `CalleeNeedsAlloc (UnaryRun Ar)` (open; checked), and for `answers` also `NaryReturns`.

## Since T4 (2026-12-01): `+to-straight` returns, given `RunEnds`

* `straightReturns_of : RunEnds → StraightReturns`.  `RunEnds`: at the state the top run leaves,
  every jump's block is there and the chains of the blocks `+chase` passes end.  It is the part of
  the block graph that fails in the middle of `+fork`, so it is not a clause of `Comp.Up`.
* Proved under it: `+to-straight` of the whole-subject code is one statement about blocks
  (`Ska/StraightTotal.lean`: `Comp.ChaseOK`, `Comp.toStraightF_isSome`); the run keeps the rest of
  the block graph (`Comp.BG`: no `%lti`, every jump to a made label, a jump with arguments to a
  block with parameters; the field `gr` of `Comp.Up`); `+kerf` adds the entry block and ops in
  front of bodies (`Comp.toStraight_of_run`).
* Checked on the real compiler (`tools/hoon/bgcheck.py`, before and after each of 8,024 runs):
  every made label has a block, no cycle of passed blocks, the label certificate `Comp.LB`.

## Since T5 (2026-12-01): `RunEnds` and `StraightReturns` are theorems

* **`runEnds : RunEnds`**, **`straightReturns : StraightReturns`** (no hypothesis).  `Comp.Up` now
  keeps the complete graph `Comp.GX` (the field `gx`): every made label has a block (`Comp.Full`)
  and the chains of passed blocks end (`Comp.ChainsEnd`).  `+oo` is the one step that breaks it, so
  the arms of `+fork` between `+oo` and the fill of the label run on `Comp.Up g g' Comp.NoG` and
  say what they fill and that the chains still end (`Comp.forkSure_ret`; `Comp.forkL_ret` reads it
  off `+fork`'s exact spec since track M49, `Ska/RunTotalSix.lean`).
* So `root` and `answers` ask of this file's leaves only `CalleeNeedsAlloc (UnaryRun Ar)` (and
  `NaryReturns` for `answers`): a caller passes `straightReturns` where `unaryReturnsOn_run` and
  `ReturnLeaves17.straight` take `StraightReturns`.

Checked on the real compiler (`tools/hoon/answers.hoon`): 56,580 `%full` pokes (46 contexts around
41 leaves, 10 contexts around those, 3 subjects) all return, and after each `%dire` returns at
every key of `code`, mono and n-ary (135,476 pokes; the same with the cache emptied before each
`%dire`, so that each compiles, and in rows of 40 `%full` pokes on one state), and 2,300 formulas
calling the arms of a core registered by `%fast` (direct callees with rings) with 14,040 `%dire`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-! ## The flags of the table are loobs (was the hypothesis `UnaryLeaves17.flags`) -/

/-- **The flags of the code table are loobs at a `PGood6` state** (G7, 2026-12-01; until then the
hypothesis `hFl` of `full17_inst` and the field `UnaryLeaves17.flags`): the invariant holds a
solution of the SCC loop that is total on the keys (`PGood4.flags`), the solution is unique on a
closed table with `InfoCalls` (P's `flagSol_uniq`), and `flagsOf` of a table whose solutions are
total gives loobs (`flagsLoob_flagsOf`). -/
theorem flagsLoob_good (st : PSt) (hg : PGood6 OptTotal st) : FlagsLoob flagsOf st.long.code := by
  have g4 := hg.good5.good4
  obtain ⟨F, hF, hFt⟩ := g4.flags
  refine flagsLoob_flagsOf ⟨F, hF⟩ fun G hG b e hb => ?_
  rw [flagSol_uniq g4.good3.good2.closed g4.info hG hF]
  exact hFt b e hb

/-! ## `+scc-of` returns -/

/-- **`+scc-of` returns** on every bell, table and `sccs` map: the hit returns the entry, the miss
runs `+tarjan` to its end (`scoMiss_total`, `sccG_miss_enc`) and its product decodes (`sccImage`). -/
theorem sccOfP_total (b : Bell) (L : LongB FinMap) (sc : FinMap Bell (FinMap Bell Unit)) :
    ∃ q, sccOfP b L sc = some q := by
  cases e : sc.get b with
  | some v => exact ⟨_, sccOfP_hit e⟩
  | none =>
    obtain ⟨r, -, hr⟩ := sccG_miss_eq (L := L) e
    obtain ⟨q, rfl⟩ := sccImage b L sc r hr
    exact ⟨q, sccOfP_of hr⟩

/-! ## `+compile-unary` returns where the model run does -/

/-- **The model of `+compile-unary`'s own run at a key's nomm**: `finishLUCMR` at a hint-free nomm,
the hinted run through rings at a hinted one (K's two gates, `cu_gate_dir_sccDS` and
`cu_gate_hint_sccDS`). -/
noncomputable def monoRun (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    Option (Straight (TreapMap mugF)) :=
  if nm.noHint then Comp.finishLUCMR (S := CSet) env nm
  else Comp.finishLUR (S := CSet) (Comp.runLCHR env snd true Option.none) nm

/-- **`monoRun` is ONE run**: `+compile-unary` on the hinted run through rings, at every nomm (the
hint-free run is its instance, `runLCHR_noHint`).  So what is proved of `runLCHR` (the asserts
that cannot fire, `Ska/RunAsserts.lean`; the walks that return, `Ska/RunTotal.lean`) is proved of
both halves of `MonoRunTotal`. -/
theorem monoRun_eq (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    monoRun env snd nm = Comp.finishLUR (S := CSet) (Comp.runLCHR env snd true Option.none) nm := by
  unfold monoRun
  split
  · rename_i h
    rw [Comp.finishLUCMR_run]
    unfold Comp.finishLUR
    rw [Comp.runLCHR_noHint env snd true nm h Option.none Comp.CGoalL.done []]
  · rfl

/-- **The gate of `+compile-unary` IS the model run, with a product that decodes**, at a key of a
`PGood6` state with `jets-hot = ~` under K's record at that key (either half). -/
theorem cuG_run (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} {COLE NM CA : Noun} {need : Bell → Option NeedOrd}
    {sure : Bell → NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hg : PGood6 OptTotal st) (hh : st.hot = A 0) (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (H : GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      e.nomm.noHint) :
    ∃ (m : FinMap Bell (Straight (TreapMap mugF))) (c : Cache FinMap (TreapMap mugF) (Noun × Noun)),
      cuG (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
          (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) =
        (monoRun (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
          (sfSnd (codeNoun flagsOf st.long.code)) e.nomm).map fun s => cuResNoun ((s, m), c) := by
  cases hd : e.nomm.noHint with
  | true =>
    rw [hd] at H
    obtain ⟨inl, D', H⟩ := H
    have H5 := gateRest5_of_Sw hg.good5
      (gateRest5Sw_of_8 he hcole (codeRingAt_of_good hg hh (hFL st hg) he hcole) H)
    obtain ⟨ht, H'⟩ := unaryGateAtS_of_good5 hg.good5 H5
    obtain ⟨CA', -, -, hR, hD, hgate⟩ := cu_gate_dir_sccDS b.toNoun (FinMap.setNoun (sccSet st.long.code b))
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE _
      (st.cache.mono.toNoun Straight.toNoun) _ inl _ ht D' H'.got H'.nomm H'.cole H'.csi H'.agree H'.rest H'.dec
      H'.dir H'.envFrom H'.ring H'.ana H'.sccsGood H'.jug H'.heights H'.table H'.callees
    obtain ⟨m, hm⟩ := H'.nmDec
    obtain ⟨c, hc⟩ := cacheNoun_of_dec hD hR.1
    refine ⟨m, c, ?_⟩
    simp only [monoRun, hd, if_true]
    rw [hm, hc] at hgate
    exact hgate
  | false =>
    rw [hd] at H
    obtain ⟨inl, D', H⟩ := H
    obtain ⟨hgot, hv⟩ := gateGot_of_key flagsOf st b e he
    obtain ⟨ht, hR, hS⟩ := heights_good5 hg.good5
    obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg.good5.good4.good3
    obtain ⟨CA', -, -, hRK, hD, hn⟩ := cu_gate_hint_sccDS b.toNoun (FinMap.setNoun (sccSet st.long.code b))
      (codeNoun flagsOf st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache) NM CA _ COLE
      (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) inl e.nomm ht D' hgot hv hcole H.csi H.agree H.rest
      H.dec H.hint (envOf_from _ _ need sure sof)
      (fun b' hb' => ⟨codeInfos_of_closed hg.good5.good4.good3.good2.closed (hFL st hg) he b'
        (hintBells_sub_infos _ _ hb'), ringAtG_of_good hg hh hcole b', rfl⟩)
      H.means H.ana hsg hcj hS (fun b' hD => calleeHSDS_of_Sw hsg hS (H.table ht hR hS b' hD)) H.callees
    obtain ⟨m, hm⟩ := H.nmDec
    obtain ⟨c, hc⟩ := cacheNoun_of_dec hD hRK.1
    refine ⟨m, c, ?_⟩
    simp only [monoRun, hd, Bool.false_eq_true, if_false]
    rw [hm, hc] at hn
    exact hn

/-- **The pill's `+compile-unary` returns exactly where the model run does**, at a key of a
`PGood6` state with `jets-hot = ~` under K's record. -/
theorem compileUnaryP_isSome (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    {st : PSt} {b : Bell} {e : VarEntry FinMap} {COLE NM CA : Noun} {need : Bell → Option NeedOrd}
    {sure : Bell → NeedOrd} {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hg : PGood6 OptTotal st) (hh : st.hot = A 0) (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (H : GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      e.nomm.noHint) :
    (compileUnaryP flagsOf b (sccSet st.long.code b) st.long st.jets st.hot st.cache).isSome =
      (monoRun (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
        (sfSnd (codeNoun flagsOf st.long.code)) e.nomm).isSome := by
  obtain ⟨m, c, hE⟩ := cuG_run hFL hg hh he hcole H
  unfold compileUnaryP
  cases hr : monoRun (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      (sfSnd (codeNoun flagsOf st.long.code)) e.nomm with
  | none =>
    rw [hr] at hE
    have hn : ¬ ∃ r, cuG (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
        (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache)) = some (cuResNoun r) := by
      rintro ⟨r, h⟩
      rw [hE] at h
      cases h
    rw [dif_neg hn]
    rfl
  | some s =>
    rw [hr] at hE
    rw [dif_pos ⟨((s, m), c), hE⟩]
    rfl

/-- **THE LEAF, pill form: `+compile-unary` returns at every key** of a `PGood6` state with
`jets-hot = ~` (the domain of K's `GateRest8All`).  Checked on the real compiler at the keys of
56,580 reached states (`tools/hoon/answers.hoon`: `%dire` with `mono` at every key). -/
def UnaryReturns (Ar : ArmsP) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap), PGood6 OptTotal st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    (Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache).isSome

/-- **THE LEAF, model form: the model run answers under K's record** (the run on `%done`, `+kerf`,
`+to-straight` do not crash on an analysed nomm with the call environment of the state; the causes
and what excludes each are in the header). -/
def MonoRunTotal : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) (COLE NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool),
    PGood6 OptTotal st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint →
    (monoRun (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      (sfSnd (codeNoun flagsOf st.long.code)) e.nomm).isSome

/-- **The model leaf at the states of `D`** (`MonoRunTotal` is it at every state).  The run reads
the callees' needs from the cache, and at a `PGood6` state that no poke reaches nothing bounds
them (`Comp.call_unalloc`), so the leaf is to be asked where the cache is the compiler's own.
Since N10 (2026-12-04) `D` reads the key too, as `UnaryReturnsOn`: the one consumer
(`unaryReturnsOn_of`) calls it at the pair it is given. -/
def MonoRunTotalOn (D : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) (COLE NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool), D st b →
    PGood6 OptTotal st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint →
    (monoRun (envOf (codeNoun flagsOf st.long.code) COLE need sure sof)
      (sfSnd (codeNoun flagsOf st.long.code)) e.nomm).isSome

theorem monoRunTotal_iff : MonoRunTotal ↔ MonoRunTotalOn fun _ _ => True :=
  ⟨fun h st b e COLE NM CA need sure sof _ => h st b e COLE NM CA need sure sof,
    fun h st b e COLE NM CA need sure sof => h st b e COLE NM CA need sure sof trivial⟩

/-- **The pill leaf at the pairs (state, key) of `D`** (`UnaryReturns Ar` is it at every pair).
Since N7 (2026-12-04) `D` reads the key too: K's record `GateRest8All` is asked at the pairs where
a poke runs the gate (`UnaryRun`), not at every key of such a state (a key other than the poke's
own may have no `sccs.cache` entry, and there the record is false, `tools/hoon/gatesccs.py`). -/
def UnaryReturnsOn (Ar : ArmsP) (D : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap), D st b → PGood6 OptTotal st → st.hot = A 0 →
    FinMap.get st.long.code b = some e →
    (Ar.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache).isSome

/-- The model form gives the pill form at the pairs of `D`, with K's record at those pairs (the
model leaf at the same pairs). -/
theorem unaryReturnsOn_of {Ar : ArmsP} {D : PSt → Bell → Prop} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal D) (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hT : MonoRunTotalOn D) : UnaryReturnsOn Ar D := by
  intro st b e hD hg hh he
  obtain ⟨-, -, -, -, -, COLE, -, -, -, hcole⟩ := gateCole_of_good hg
  obtain ⟨NM, CA, need, sure, sof, H⟩ := hGR st b e COLE hD hg hh he hcole
  rw [hUA, compileUnaryP_isSome hFL hg hh he hcole H]
  exact hT st b e COLE NM CA need sure sof hD hg hh he hcole H

/-- The leaf at every pair gives it at the pairs of `D`. -/
theorem unaryReturnsOn_all {Ar : ArmsP} (hT : UnaryReturns Ar) (D : PSt → Bell → Prop) : UnaryReturnsOn Ar D :=
  fun st b e _ => hT st b e

/-- The model form gives the pill form, with K's record at every pair (`W := fun _ _ => True`,
the form of `GateRest8All` that the pill refutes: kept as the instance, no user). -/
theorem unaryReturns_of {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal fun _ _ => True)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hT : MonoRunTotal) : UnaryReturns Ar :=
  fun st b e => unaryReturnsOn_of hUA hGR hFL
    (fun st b e COLE NM CA need sure sof _ => hT st b e COLE NM CA need sure sof) st b e trivial

/-! ## What `MonoRunTotal` still asks: `+to-straight`, and one invariant of the cache -/

/-- **The case `%6` under `%next`** returns and keeps the invariant of the run (`Comp.SixT`: the
arms `+leap`, `+fork`, `+sect`, `+insert-hop`, `+copy-tag`), as every other case does
(`Comp.runLCHR_ret`). -/
def SixNextReturns : Prop :=
  ∀ (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool), Comp.SixT CSet (TreapMap mugF) env snd true

/-- **`SixNextReturns` holds** (`Comp.sixT`, `Ska/RunTotalSix.lean`: phase L `Comp.leapOK_of`, phase S
`Comp.sixSimpleT`, phase F `Comp.sixForkT`). -/
theorem sixNextReturns : SixNextReturns := fun env snd => Comp.sixT env snd true

/-- **Leaf (b): `+to-straight` returns** on what the top run and `+kerf` leave (`+kerf` itself
returns, `Comp.kerf_ret`). -/
def StraightReturns : Prop :=
  ∀ (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : Comp.NextL CSet)
    (g1 g2 : Comp.Gen (TreapMap mugF)) (o sub : Nat), Comp.RunPre env snd true Option.none nm →
    Comp.runLCHR env snd true Option.none nm (Comp.CGoalL.done : Comp.CGoalL CSet) [] Comp.gen0 = some (nex, g1) →
    Comp.kerf nex g1 = some ((o, sub), g2) →
    (Comp.toStraightF g2.cond g2.blocks (Comp.Need.this sub) o).isSome = true

/-- **What `StraightReturns` asks of the run** (README Gaps 34, T4; a theorem since T5, `runEnds`): at the state the top run leaves,
every jump's block is there and the chains of the blocks `+chase` passes (`Comp.Byp`: no parameter,
no op, a `%hop`) end.  The first holds where every made label has a block (`+fork` reserves labels
and fills them later, so it fails in the middle of `+fork`); for the second `Comp.acc_of_lb` gives a
certificate in the labels (`Comp.LB`, `Ska/StraightTotal.lean`: the passed blocks hop down, but for
the shapes `+fork` makes).  "Every made label has a block" and `LB` are checked on the real compiler
before and after each of 8,024 runs (`tools/hoon/bgcheck.py`).  Everything else `+to-straight` asks
is proved: the run keeps the block graph `Comp.BG` (no `%lti`, every jump to a made label, a jump
with arguments to a block with parameters: the field `gr` of `Comp.Up`), and `+kerf` and `+chase`
return under these (`Comp.toStraight_of_run`). -/
def RunEnds : Prop :=
  ∀ (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : Comp.NextL CSet)
    (g1 : Comp.Gen (TreapMap mugF)), Comp.RunPre env snd true Option.none nm →
    Comp.runLCHR env snd true Option.none nm (Comp.CGoalL.done : Comp.CGoalL CSet) [] Comp.gen0 = some (nex, g1) →
    (∀ k b, HoonMap.get g1.blocks k = some b → ∀ j ∈ Comp.finTs b.fin, Comp.HasB g1 j.there) ∧
      ∀ x, Acc (fun t k => Comp.Byp g1.blocks k t) x

/-- **`+to-straight` returns, given `RunEnds`**: the run from the empty state keeps `Comp.BG`
(`Comp.runLCHR_ret`, the field `gr` of `Comp.Up`), its result is a good `next`, and
`Comp.toStraight_of_run` does `+kerf` and `+chase`. -/
theorem straightReturns_of (h : RunEnds) : StraightReturns := by
  intro env snd nm nex g1 g2 o sub hpre e1 e2
  obtain ⟨nex', g1', e', π', w, d, n, -⟩ :=
    Comp.runLCHR_ret (S := CSet) (Map := TreapMap mugF) env snd true (Comp.sixT env snd true) nm Option.none hpre
      (Δ := fun _ => False) (fun o => o) Comp.CGoalL.done [] Comp.gen0 Comp.gen0_drop Comp.gen0_below Comp.bgx_gen0 trivial trivial
  rw [e1] at e'
  cases e'
  obtain ⟨pres, ends⟩ := h env snd nm nex g1 hpre e1
  exact Comp.toStraight_of_run (w.1.gr Comp.bg_gen0) n d pres ends e2

/-- **`RunEnds` holds** (T5): the run from the empty state keeps the complete graph (`Comp.GX`, the
field `gx` of `Comp.Up`: every made label has a block, the chains of passed blocks end), and with
the block graph (`Comp.BG`: every jump leads to a made label) every jump's block is there. -/
theorem runEnds : RunEnds := by
  intro env snd nm nex g1 hpre e1
  obtain ⟨nex', g1', e', π', w, d, n, -⟩ :=
    Comp.runLCHR_ret (S := CSet) (Map := TreapMap mugF) env snd true (Comp.sixT env snd true) nm Option.none hpre
      (Δ := fun _ => False) (fun o => o) Comp.CGoalL.done [] Comp.gen0 Comp.gen0_drop Comp.gen0_below Comp.bgx_gen0 trivial trivial
  rw [e1] at e'
  cases e'
  have bg := w.1.gr Comp.bg_gen0
  have gx := w.1.gx Comp.bg_gen0 Comp.gx_gen0
  refine ⟨fun k b hk j hj => ?_, gx.2⟩
  obtain ⟨j1, j2, -⟩ := (bg.blk k b hk).2.2.2 j hj
  exact gx.1 _ j1 j2

/-- **Leaf (b) holds: `+to-straight` returns** on what the top run and `+kerf` leave. -/
theorem straightReturns : StraightReturns := straightReturns_of runEnds

/-- **K's record gives what the run reads** (`Comp.RunPre`) at the states of `D`: `%10` axes not
`0` and the callees' code entries (in the record: `HintOkM`, `DirOk`, and `CodeClosed` of `PGood6`),
and for each direct callee a need that `+need-ord-alloc-regs` accepts (`Comp.OrdAlloc`), which NO
field of the record gives (`CalleeNeedsAlloc`, `recordRunPre_of`). -/
def RecordRunPre (D : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) (COLE NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool), D st b →
    PGood6 OptTotal st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint →
    Comp.RunPre (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) (sfSnd (codeNoun flagsOf st.long.code))
      true Option.none e.nomm

/-- **Leaf (c), THE CACHE INVARIANT: every need `+callee-need` hands out is one
`+need-ord-alloc-regs` accepts** (`Comp.OrdAlloc`: no pair and no `%both` of two `[%none ~]`), at
the states of `D`: for every callee whose need the run of a key reads (`hintKeyBells`), the need K's
record has for it.  With `jets-hot = ~` that need is the `need` of an entry of `nary.cache` (the
finished n-ary map of the key's SCC, or a callee outside it, read from the cache or compiled into
it), and `+bake-need-ord` / `+need-to-ordered` give no such pair; no field of `PGood6` or of the
record says so.  Checked on the real compiler (`tools/hoon/ordalloc.hoon`): after every poke of
102,120 cases with 262,444 `%dire` (and 2,300 cases through rings, 40 `%full` in a row), every need
of `nary.cache` and `mono.cache` passes the two asserts (341,166 needs, 27,334 with a `[%none ~]`
part).

N10 (2026-12-04): `D` is a class of PAIRS (state, key), and the leaf is asked at the key `b` whose
run reads the callees' needs.  Until then `D` was a class of states (`UnaryRunAt Ar`: a poke runs
the gate at SOME bell) and the leaf was asked at EVERY key of such a state (X5 2.2); the consumers
(`recordRunPre_of`, `monoRunTotalOn_of_leaves`, `unaryReturnsOn_of`) pass the pair on, and the
last one is called at `UnaryRun Ar st b`. -/
def CalleeNeedsAlloc (D : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) (COLE NM CA : Noun) (need : Bell → Option NeedOrd) (sure : Bell → NeedOrd)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool), D st b →
    PGood6 OptTotal st → st.hot = A 0 → FinMap.get st.long.code b = some e →
    slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
    GateRestAt flagsOf st b e NM CA COLE (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) e.nomm.noHint →
    ∀ b' ∈ hintKeyBells e.nomm, ∀ nb, need b' = some nb → Comp.OrdAlloc nb

/-- A hint-free nomm of the class `DirOk` is of the class `HintOkM`, with the same callees read. -/
theorem dirOk_hint : ∀ n : Nomm, DirOk n = true → HintOkM n = true ∧ hintKeyBells n = keyBells n
  | Nomm.cons p q, h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h.1
    obtain ⟨hq, eq⟩ := dirOk_hint q h.2
    simp [HintOkM, hintKeyBells, keyBells, hp, hq, ep, eq]
  | Nomm.n0 _, _ => by simp [HintOkM, hintKeyBells, keyBells]
  | Nomm.n1 _, _ => by simp [HintOkM, hintKeyBells, keyBells]
  | Nomm.n2 p q Option.none, h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h.1
    obtain ⟨hq, eq⟩ := dirOk_hint q h.2
    simp [HintOkM, hintKeyBells, keyBells, hp, hq, ep, eq]
  | Nomm.n2 p q (some (b, k)), h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h.1
    obtain ⟨hq, eq⟩ := dirOk_hint q h.2
    simp [HintOkM, hintKeyBells, keyBells, hp, hq, ep, eq]
  | Nomm.n3 p, h => by
    simp only [DirOk] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h
    simp [HintOkM, hintKeyBells, keyBells, hp, ep]
  | Nomm.n4 p, h => by
    simp only [DirOk] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h
    simp [HintOkM, hintKeyBells, keyBells, hp, ep]
  | Nomm.n5 p q, h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h.1
    obtain ⟨hq, eq⟩ := dirOk_hint q h.2
    simp [HintOkM, hintKeyBells, keyBells, hp, hq, ep, eq]
  | Nomm.n6 p q r, h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h.1.1
    obtain ⟨hq, eq⟩ := dirOk_hint q h.1.2
    obtain ⟨hr, er⟩ := dirOk_hint r h.2
    simp [HintOkM, hintKeyBells, keyBells, hp, hq, hr, ep, eq, er]
  | Nomm.n7 p q, h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hp, ep⟩ := dirOk_hint p h.1
    obtain ⟨hq, eq⟩ := dirOk_hint q h.2
    simp [HintOkM, hintKeyBells, keyBells, hp, hq, ep, eq]
  | Nomm.n10 a v q, h => by
    simp only [DirOk, Bool.and_eq_true] at h
    obtain ⟨hv, ev⟩ := dirOk_hint v h.1.2
    obtain ⟨hq, eq⟩ := dirOk_hint q h.2
    simp [HintOkM, hintKeyBells, keyBells, hv, hq, ev, eq, h.1.1]
  | Nomm.n11s _ _ _, h => by simp [DirOk] at h
  | Nomm.n11d _ _ _ _, h => by simp [DirOk] at h
  | Nomm.n12 _ _, h => by simp [DirOk] at h
  | Nomm.mean _ _ _ _ _, h => by simp [DirOk] at h

/-- **`RunPre` of the whole-subject run** (`mono` `&`) on a nomm of the class `HintOkM`, from the
code entries of its direct callees and, for each whose need the run reads, a need that
`+need-ord-alloc-regs` accepts; `snd` answers `&` at `[%none ~]` (`sfSnd_none`). -/
theorem runPre_of_hint {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : ∀ n, snd n NeedOrd.none = true) :
    ∀ (nm : Nomm) (sup : Option Nomm), HintOkM nm = true → (∀ b ∈ hintBells nm, (env.cod b).isSome = true) →
      (∀ b ∈ hintKeyBells nm, ∃ nb, env.need b = some nb ∧ Comp.OrdAlloc nb) → Comp.RunPre env snd true sup nm
  | Nomm.cons p q, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨runPre_of_hint hs p sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n0 _, _, _, _, _ => by rw [Comp.RunPre]; trivial
  | Nomm.n1 _, _, _, _, _ => by rw [Comp.RunPre]; trivial
  | Nomm.n2 p q Option.none, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨fun b key e => (by cases e),
      runPre_of_hint hs p sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n2 p q (some (b, k)), sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append, List.mem_cons] at hc hk
    rw [Comp.RunPre]
    refine ⟨fun b' key e => ?_,
      runPre_of_hint hs p sup h.1 (fun x hx => hc x (Or.inr (Or.inl hx))) (fun x hx => hk x (Or.inr (Or.inl hx))),
      runPre_of_hint hs q sup h.2 (fun x hx => hc x (Or.inr (Or.inr hx))) (fun x hx => hk x (Or.inr (Or.inr hx)))⟩
    cases e
    refine ⟨hc b (Or.inl rfl), ?_⟩
    rcases k with _ | (a | ⟨c, d⟩)
    · obtain ⟨nb, e, ha⟩ := hk b (Or.inl (by simp [keyHead]))
      exact ⟨nb, e, ha, fun h => by cases h⟩
    · obtain ⟨nb, e, ha⟩ := hk b (Or.inl (by simp [keyHead]))
      exact ⟨nb, e, ha, fun h => by cases h⟩
    · exact ⟨NeedOrd.this, rfl, trivial, fun h => by cases h⟩
  | Nomm.n3 p, sup, h, hc, hk => by
    simp only [HintOkM] at h
    rw [Comp.RunPre]
    exact runPre_of_hint hs p sup h hc hk
  | Nomm.n4 p, sup, h, hc, hk => by
    simp only [HintOkM] at h
    rw [Comp.RunPre]
    exact runPre_of_hint hs p sup h hc hk
  | Nomm.n5 p q, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨runPre_of_hint hs p sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n6 p q r, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨runPre_of_hint hs p sup h.1.1 (fun b hb => hc b (Or.inl (Or.inl hb))) (fun b hb => hk b (Or.inl (Or.inl hb))),
      runPre_of_hint hs q sup h.1.2 (fun b hb => hc b (Or.inl (Or.inr hb))) (fun b hb => hk b (Or.inl (Or.inr hb))),
      runPre_of_hint hs r sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n7 p q, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨runPre_of_hint hs p sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q (some p) h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n10 a v q, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨h.1.1, runPre_of_hint hs v sup h.1.2 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n11s _ q _, sup, h, hc, hk => by
    simp only [HintOkM] at h
    rw [Comp.RunPre]
    exact runPre_of_hint hs q sup h hc hk
  | Nomm.n11d _ hh q _, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨runPre_of_hint hs hh sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.n12 p q, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨runPre_of_hint hs p sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩
  | Nomm.mean p _ q _ _, sup, h, hc, hk => by
    simp only [HintOkM, Bool.and_eq_true] at h
    simp only [hintBells, hintKeyBells, List.mem_append] at hc hk
    rw [Comp.RunPre]
    exact ⟨⟨fun _ => rfl, fun _ => hs p⟩,
      runPre_of_hint hs p sup h.1 (fun b hb => hc b (Or.inl hb)) (fun b hb => hk b (Or.inl hb)),
      runPre_of_hint hs q sup h.2 (fun b hb => hc b (Or.inr hb)) (fun b hb => hk b (Or.inr hb))⟩

/-- **`RecordRunPre D` from the cache invariant**: the class and the callees with a need are in K's
record (`hint` / `dir`, `callees`), the callees' code entries are `CodeClosed` of `PGood6`. -/
theorem recordRunPre_of {D : PSt → Bell → Prop} (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hA : CalleeNeedsAlloc D) : RecordRunPre D := by
  intro st b e COLE NM CA need sure sof hD hg hh he hcole H
  have hA' := hA st b e COLE NM CA need sure sof hD hg hh he hcole H
  have hcode : ∀ b' ∈ hintBells e.nomm,
      ((envOf (codeNoun flagsOf st.long.code) COLE need sure sof).cod b').isSome = true := fun b' hb' => by
    obtain ⟨c, hc⟩ := codeInfos_of_closed hg.good5.good4.good3.good2.closed (hFL st hg) he b'
      (hintBells_sub_infos _ _ hb')
    show (Compiler.codeOf (codeNoun flagsOf st.long.code) b').isSome = true
    rw [hc]; rfl
  have need_of : ∀ {SCC : Noun} {D' : Bell → Prop} {ctx : Noun} {x0 : GenRest} {b' : Bell},
      AnyCalleeH (envOf (codeNoun flagsOf st.long.code) COLE need sure sof) SCC D' ctx x0 b' →
      ∃ nb, need b' = some nb := fun h => h.elim (fun ⟨nb, e, _⟩ => ⟨nb, e⟩) (fun ⟨_, _, nb, e⟩ => ⟨nb, e⟩)
  cases hd : e.nomm.noHint with
  | true =>
    rw [hd] at H
    obtain ⟨inl, D', H⟩ := H
    obtain ⟨hk, ek⟩ := dirOk_hint e.nomm H.dir
    exact runPre_of_hint (sfSnd_none _) e.nomm Option.none hk hcode fun b' hb' => by
      obtain ⟨nb, enb⟩ := need_of (H.callees b' (ek ▸ hb'))
      exact ⟨nb, enb, hA' b' hb' nb enb⟩
  | false =>
    rw [hd] at H
    obtain ⟨inl, D', H⟩ := H
    exact runPre_of_hint (sfSnd_none _) e.nomm Option.none H.hint hcode fun b' hb' => by
      obtain ⟨nb, enb⟩ := need_of (H.callees b' hb')
      exact ⟨nb, enb, hA' b' hb' nb enb⟩

/-- **The model run answers on a nomm with `RunPre`**, given `+to-straight`: the run on `%done`
returns a result `+kerf` takes (`Comp.runLCHR_kerfPre`, with `Comp.sixT`), `+kerf` returns
(`Comp.finishLUR_isSome`). -/
theorem monoRun_isSome {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} (hs : StraightReturns)
    (hpre : Comp.RunPre env snd true Option.none nm) : (monoRun env snd nm).isSome = true := by
  obtain ⟨nex, g1, e, hk⟩ :=
    Comp.runLCHR_kerfPre (S := CSet) (Map := TreapMap mugF) env snd true (Comp.sixT env snd true) hpre
  rw [monoRun_eq]
  exact Comp.finishLUR_isSome e hk fun o sub g2 e2 => hs env snd nm nex g1 g2 o sub hpre e e2

/-- **`MonoRunTotal` at the states of `D` from the two leaves** (`+to-straight` returns, K's record
gives `RunPre`). -/
theorem monoRunTotalOn_of_leaves {D : PSt → Bell → Prop} (hs : StraightReturns) (hr : RecordRunPre D) : MonoRunTotalOn D :=
  fun st b e COLE NM CA need sure sof hD hg hh he hcole H =>
    monoRun_isSome hs (hr st b e COLE NM CA need sure sof hD hg hh he hcole H)

/-- **The states at which a poke runs `+compile-unary`** (`UnaryRun` at some bell).  Until N10
(2026-12-04) the class of `CalleeNeedsAlloc` in the top theorem, which now asks it at the pairs
`UnaryRun Ar`; kept for `Glue/TopClassCheck.lean` (no other user). -/
def UnaryRunAt (Ar : ArmsP) (st : PSt) : Prop := ∃ b, UnaryRun Ar st b

/-- **`UnaryReturnsOn` at the pairs where a poke runs `+compile-unary`** (`UnaryRun`), from
`+to-straight` and the cache invariant at those states (and K's record at those pairs). -/
theorem unaryReturnsOn_run {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hGR : GateRest8All flagsOf OptTotal (UnaryRun Ar))
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hs : StraightReturns) (hA : CalleeNeedsAlloc (UnaryRun Ar)) : UnaryReturnsOn Ar (UnaryRun Ar) :=
  unaryReturnsOn_of hUA hGR hFL (monoRunTotalOn_of_leaves hs (recordRunPre_of hFL hA))

/-- The pill form gives the model form (at every record: the gate is the run). -/
theorem monoRunTotal_of {Ar : ArmsP} (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code) (hU : UnaryReturns Ar) : MonoRunTotal := by
  intro st b e COLE NM CA need sure sof hg hh he hcole H
  rw [← compileUnaryP_isSome hFL hg hh he hcole H, ← hUA]
  exact hU st b e hg hh he

/-! ## `root` -/

/-- **`RootAnswersOnR` at the states of `I17`** from the route, `UnaryAtR` and the leaf
`UnaryReturns`: after `+ska-poke`, `+scc-of` returns at the root (`sccOfP_total`), the state
`+compiled-mono` runs on is `PGood6` with the root a key (`good6_mid`, `mid_key`), `+compile-unary`
returns there, and its straight is the reference's up to `SameO` (`unaryMid16`). -/
theorem rootAnswers17 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    (hR : Route14 Ar env jet fold frozen bf) (hU : UnaryAtR Ar ref true) (hT : UnaryReturnsOn Ar (UnaryRun Ar)) :
    RootAnswersOnR Ar libP ref I17 := by
  intro st s f r hi _ hk _
  have hg := hi.2.good8.good7.good6
  have hh := hi.2.hot
  obtain ⟨q, hq⟩ := sccOfP_total r.1 r.2.1 st.cache.sccs
  have e3 : Ar.sccOf r.1 r.2.1 st.cache.sccs = some q := by rw [hR.sccOf]; exact hq
  have hK := skaKeeps_of_armP Ar hR.skaPoke jetsOfGood_P
  obtain ⟨⟨eb, heb⟩, hq1⟩ := mid_key hR.skaPoke hR.sccOf st s f hg.good5 r hk q e3
  have hm := good6_mid hR.skaPoke hK (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
    st s f hg r hk q e3
  have hrun : UnaryRun Ar { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } r.1 :=
    ⟨midSt st r, q, Or.inr ⟨st, s, f, r, hi.1.1, hk, rfl, rfl⟩, e3, rfl⟩
  obtain ⟨⟨⟨s', n⟩, c'⟩, hu⟩ := Option.isSome_iff_exists.1 (hT _ r.1 eb hrun hm hh heb)
  rw [← hq1] at hu
  obtain ⟨⟨x, hx, -⟩, -⟩ := unaryMid16 hR hU hg (fun _ => hh) hk e3 hrun hu
  exact ⟨x, hx⟩

/-! ## `answers` -/

/-- **ONE leaf (track I: the SCC loop's totality)**: where the reference has an n-ary form at a
reached state and bell and `nary.cache` has no entry, `+compile-scc` on the SCC `+scc-of` gave
returns, and the map it returns holds the bell; asked at the states whose table is in `W` (every
table by default; `full17_inst` asks it at the tables the pokes pass through).  Checked on the real
compiler with `UnaryReturns` (`tools/hoon/answers.hoon`: `%dire` without `mono` at every key).
At a hinted n-ary member the premise is false while the reference has no hint case (track I7's
finding F3: `refS .. b false = none` there), so the leaf says nothing of those bells. -/
def NaryReturns (Ar : ArmsP) (ref : Ref FinMap (TreapMap mugF) Noun Noun) (W : LongB FinMap → Prop := fun _ => True) :
    Prop :=
  ∀ (st : PSt) b s (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)), W st.long → Rd17 Ar st b →
    InvSR Ar libP ref st →
    ref st.long st.jets st.hot b false = some s → Ar.sccOf b st.long st.cache.sccs = some q →
    Treap.get st.cache.nary b = none →
    ∃ r x, Ar.compileScc q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some r ∧ Treap.get r.1 b = some x

/-- The whole-subject forms of `refS` are at keys of the table. -/
theorem refS_key {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {s : Straight (TreapMap mugF)} (hs : refS D L j h b true = some s) : ∃ e, FinMap.get L.code b = some e := by
  rw [refS_true] at hs
  simp only [refDHR, if_true, realOf] at hs
  cases e : Treap.get L.code b with
  | none => rw [e] at hs; cases hs
  | some v => exact ⟨v, e⟩

/-- **`AnswersOn Ar ref (Rd17 Ar)`** (the field `answers` of `CompStateOnR`) at any reference whose whole-subject forms are at
keys, from the route and the two leaves: `+scc-of` returns (`sccOfP_total`); with `mono`, a hit of
`mono.cache` or `+compile-unary` at the key of a `PGood6` state (`dire_mid` at a reached state,
`good6_mid` / `mid_key` at the mid state of `%full`); without, a hit of `nary.cache` or
`NaryReturns`; `+optimize` is a function of the model. -/
theorem answers17 {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} {ref : Ref FinMap (TreapMap mugF) Noun Noun}
    (hR : Route14 Ar env jet fold frozen bf)
    (hKey : ∀ (L : LongB FinMap) (j h : Noun) b s, ref L j h b true = some s → ∃ e, FinMap.get L.code b = some e)
    (hT : UnaryReturnsOn Ar (UnaryRun Ar)) (hN : NaryReturns Ar ref) : AnswersOn Ar ref (Rd17 Ar) := by
  intro st b m s hrd hI hr
  obtain ⟨q, hq⟩ := sccOfP_total b st.long st.cache.sccs
  have e3 : Ar.sccOf b st.long st.cache.sccs = some q := by rw [hR.sccOf]; exact hq
  cases m with
  | false =>
    simp only [compileStep, e3, Option.bind_some, Bool.false_eq_true, if_false, compiledNary]
    cases hn : Treap.get st.cache.nary b with
    | some x => rfl
    | none =>
      obtain ⟨r, x, h1, h2⟩ := hN st b s q trivial hrd hI hr e3 hn
      simp [h1, h2]
  | true =>
    obtain ⟨e, he⟩ := hKey _ _ _ _ _ hr
    have key : q.1 = sccSet st.long.code b ∧ PGood6 OptTotal { st with cache := { st.cache with sccs := q.2 } } := by
      rcases hrd.1.2 with ⟨-, hg⟩ | ⟨st0, s0, f0, r, ⟨-, hg⟩, e1, rfl, rfl⟩
      · exact dire_mid hR.sccOf hg he e3
      · have hK := skaKeeps_of_armP Ar hR.skaPoke jetsOfGood_P
        exact ⟨(mid_key hR.skaPoke hR.sccOf st0 s0 f0 hg.good5 r e1 q e3).2,
          good6_mid hR.skaPoke hK (sccOfKeeps_of hR.sccOf) (sccOfIsK_of hR.sccOf) tarjanExists jetsOfCole6_P
            st0 s0 f0 hg r e1 q e3⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1
      (hT { st with cache := { st.cache with sccs := q.2 } } b e (unaryRun_of_rd hrd.1 e3) key.2 hrd.2 he)
    rw [← key.1] at hu
    simp only [compileStep, e3, Option.bind_some, if_true, compiledMono]
    cases hm : Treap.get st.cache.mono b with
    | some x => rfl
    | none => simp [hu]

/-- **`AnswersOn` at `refS D`** from the two leaves. -/
theorem answers17_refS {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {env : Env Noun}
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool} {bf : BEnv FinMap → Nat}
    (hR : Route14 Ar env jet fold frozen bf) (hT : UnaryReturnsOn Ar (UnaryRun Ar)) (hN : NaryReturns Ar (refS D)) :
    AnswersOn Ar (refS D) (Rd17 Ar) :=
  answers17 hR (fun _ _ _ _ _ h => refS_key h) hT hN

end Glue
end SkaModel
end Formalization

-- N10 (2026-12-04): the statements changed with `CalleeNeedsAlloc` (a class of pairs)
open Formalization SkaModel Glue in
#check @Glue.CalleeNeedsAlloc
open Formalization SkaModel Glue in
#check @Glue.RecordRunPre
open Formalization SkaModel Glue in
#check @Glue.MonoRunTotalOn
open Formalization SkaModel Glue in
#check @Glue.monoRunTotal_iff
open Formalization SkaModel Glue in
#check @Glue.unaryReturnsOn_of
open Formalization SkaModel Glue in
#check @Glue.recordRunPre_of
open Formalization SkaModel Glue in
#check @Glue.monoRunTotalOn_of_leaves
open Formalization SkaModel Glue in
#check @Glue.unaryReturnsOn_run
open Formalization SkaModel Glue in
#print axioms Glue.unaryReturnsOn_run
