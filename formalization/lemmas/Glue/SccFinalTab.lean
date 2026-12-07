import lemmas.Glue.LeavesOfM2
import lemmas.Glue.PokeOtherFast
import lemmas.Glue.Instance17

/-!
# `SccFinal` (the field `fin` of `FinTabOK`) from the leaves of the table (track K57, 2026-12-05)

Until this track `sccFinal_at17` (`Glue/SccFinalSide.lean`) took the loop's leaves a SECOND time, at
the rest predicate `RNest` (`LoopLeaves`: the sweeps not static, `agree`, `rinl`), and the one-bell
gate fact `SccGate` as a leaf.  Here the three cases of the gate are read off the SAME record
`TableLeaves` that the gate record of `+compile-unary` reads (`sccRet_of_leaves`,
`Glue/GateTableLeaves.lean`, over the kind), at the kind `nestKindOf F st NARY MONO` of `RNest`:

* `sccGate_of_ret`: `SccRet` at that kind is `SccGate`;
* `OneFData`: `F` admits the data of the table's one-bell compile (the one-bell twin of the field
  `fdata` of `LoopOwn`: a property of the `F` the prover picks);
* **`sccRet_finW`**: the gate's return at that kind from `TableLeaves` at the kind, `OneFData` in the
  class `OneCls` and the kind's leaf outside it;
* `FinLeft`: what is left at a pair where `SccFinal` is asked, each field with its kind;
* **`sccFinal_of_m2`**, `fin_of_m2`: `SccFinal` from `FinLeft` at every such pair.

Track K58 (2026-12-05), the field `cache`: `kindLeaf_finW` (the kind's leaf of a one-bell callee, cut
out of `sccRet_finW`), `leaves_of_rest` (`TableLeaves` at a kind from `FinRest`, cut out of
`sccFinal_of_m2`; K59: `FinRest` is `FinLeft` without its two state facts), **`unaryNest_of_leaves`** (the cache `+compile-unary` returns: `mono.cache`
unchanged, every pair of `nary.cache` old or a `FinW`; the gate by `sccRet_finW`, the mono run by
`unaryCache_of_parts` at the kind of `RNest`), **`unaryWrites_of_left`** (the link `UnaryWrites` is a
THEOREM from `FinLeft` and the leaf `callees` at the `UnaryRun` pairs) and `cache_of_left`.

Track T1b (2026-12-07): `sccRet_of_left` (the gate's return from `FinLeft` at a member, cut out of
`sccFinal_of_m2`, which reads it; `naryReturns_of_rest`, `Glue/NaryRest.lean`, reads it too).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **`SccRet` at the kind of `RNest` is the gate fact `SccGate`**: the returned cache has
`mono.cache` unchanged and every pair of its `nary.cache` is an old pair or a `FinW` (the kind),
its `nary.cache` is a map (the agreement), and the returned map is a map inside it. -/
theorem sccGate_of_ret {F : FinData} {st : PSt} {SC0 : Noun} {inl : Noun → Option Nomm} {env : Comp.CallEnv}
    {sc : FinMap Bell Unit} {c0 : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (h : SccRet (Compiler.RKD SC0 (nestKindOf F st (c0.nary.toNoun Straight.toNoun)
      (c0.mono.toNoun Straight.toNoun)) inl (fun _ => False)) env st sc c0) : SccGate F st sc c0 := by
  intro M CA' hn
  obtain ⟨M', CA'', hn', hR, hA, -, hM, hsub⟩ := h
  have e : (some (C M CA') : Option Noun) = some (C M' CA'') := hn.symm.trans hn'
  simp only [Option.some.injEq, Noun.cell.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨NR, REST, hc, hw⟩ := hR.2
  have hc' : CA' = C NR (C (c0.mono.toNoun Straight.toNoun) REST) := hc
  subst hc'
  obtain ⟨-, NR1, MO, SC, INL, SU, hc1, hNR, -, -, -⟩ := hA
  have hc1' : C NR (C (c0.mono.toNoun Straight.toNoun) REST) = cacheN NR1 MO SC INL SU := hc1
  simp only [cacheN, Noun.cell.injEq] at hc1'
  obtain ⟨rfl, -⟩ := hc1'
  refine ⟨NR, REST, rfl, hNR, hM, fun k v hg => ?_, hw⟩
  obtain ⟨NU, hNU, hgu⟩ := hsub k v hg
  have e2 : NU = NR := by simpa [nock_exec] using hNU.symm
  rw [← e2]
  exact hgu

open Comp in
/-- **MODEL FACT (a property of the `F` the prover picks; the one-bell twin of `LoopOwn.fdata`):
`F` admits the data of the table's one-bell compile of `b`**: the table's environment `envFinT` of
the bell with the rings of `call.cole`, the nomm of `+inlined`, the shape `+shape-collapse` gives
after the model's run there, and the finish `~`.  This is the tie of `F` to the finisher of K's
record `OneCalleeS` that the docstring of `NestCalleeLeaves` said was missing: with it the kind's
leaf `KindLeafAt` of a one-bell callee is a theorem (`kindLeafAt_tabOne`).  No statement about the
pill.  NOT INSTANTIATED at `F := FinS2 D`: there it asks a configuration `D` admits with
`r.scc = [b]` whose `envDoneS2` at the swept state IS this environment, and `FinAt` at it. -/
def OneFData (F : FinData) (st0 : PSt) (L : LongB FinMap) (COLE : Noun) (b : Bell) : Prop :=
  ∀ (cape : Cape) (DATA FOL : Noun) (e : CallEnv) (nm : Nomm) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd),
    b = ⟨Sock.mk cape DATA, FOL⟩ → envFinT L b = some e → Compiler.inlSt L.code b.toNoun = some nm →
    runLCS2 ({ e with ring := ringOf COLE } : CallEnv) (sfSnd (codeNoun flagsOf L.code)) Option.none nm
      (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1) →
    shapeColT nex.laz cape = some ord →
    F st0 b ({ e with ring := ringOf COLE } : CallEnv) nm ord none

open Classical in
/-- **THE KIND'S LEAF OF A ONE-BELL CALLEE AT THE KIND OF `RNest`** (track K58: cut out of
`sccRet_finW`, for the mono run of `+compile-unary` too): in the class `OneCls` it is
`kindLeafAt_tabOne` with `hone` (`OneFData`), outside the class it is `hout`. -/
theorem kindLeaf_finW {Cls : Straight (TreapMap mugF) → Prop} {F : FinData} {st0 st : PSt}
    {COLE NARY MONO : Noun} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (hL : st0.long = st.long)
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (lv : TableLeaves F st0 st.long st.cache.sccs st.jets COLE (nestKindOf F st0 NARY MONO) (A 0) sof)
    (hone : ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true → OneCls st.long COLE (A 0) b' →
      OneFData F st0 st.long COLE b')
    (hout : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true → ¬ OneCls st.long COLE (A 0) b' →
      KindLeafAt (nestKindOf F st0 NARY MONO)
        (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b') :
    ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true →
      CCBelowD (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (nestKindOf F st0 NARY MONO)
        (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) ht (InSc st.cache.sccs) (ht b'.toNoun) →
      KindLeafAt (nestKindOf F st0 NARY MONO) (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs)
        (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b' := by
  intro ht hR hS b' hD hd hIH
  have hg5 := hg6.good5
  obtain ⟨⟨CALL, G⟩, hcm⟩ := gateSt_good hg6 hh hcole
  have hkey : ∀ b', InSc st.cache.sccs b' → ∃ e, FinMap.get st.long.code b' = some e := by
    rintro b' ⟨S, hS⟩
    have hself := (hg5.good4.good3.good2.cache.sccs b' S hS).1
    rw [hg5.sccsIs b' S hS] at hself
    exact (sccSet_get.1 hself).1
  by_cases hc : OneCls st.long COLE (A 0) b'
  · obtain ⟨eb, heb⟩ := hkey b' hD
    exact kindLeafAt_tabOne G (codeAna_of_good hg5) hcole hcm (fun c => (ringAtG_of_good hg6 hh hcole c).2.1) sof
      hg5.good4.good3.good2.closed hg5.good4.info (trapCalls_of_sites hg5.good4.sites) hFL hg5.sccsIs hg5.sccsClosed
      hR hS hD hd hc (lv.ans b' hD hd hc) hIH
      (fun cape DATA FOL e nm nex g1 ord s hb he hn hrunL hcol hfin =>
        Or.inr ⟨b', _, nm, ord, none, cape, DATA, s, rfl, rfl,
          hone b' hD hd hc cape DATA FOL e nm nex g1 ord hb he hn hrunL hcol, by rw [hb],
          by rw [hL]; simp [realOf, tget_fin, heb], by rw [hL]; exact hfin⟩)
  · exact hout ht hR hS b' hD hd hc

/-- **THE GATE'S RETURN AT THE KIND OF `RNest`, FROM THE LEAVES OF THE TABLE** (track K57):
`sccRet_of_leaves` at the kind `nestKindOf F st0 NARY MONO` (`NARY`, `MONO` the state's caches):
at a `PGood6` state `st` with `jets-hot = ~` whose key has its `sccs.cache` entry, the gate
`+compile-scc-in` returns, `mono.cache` is unchanged and every pair of the returned `nary.cache` is
an old pair or a `FinW F st0`.  `st0` is the state `F` and `FinW` name: it has the table of `st`
(`hL`); `SccFinal` asks the pairs at the state BEFORE `+scc-of`, the gate runs after it.
Beyond the record `TableLeaves` at this kind (`lv`) and `agree0` (`hagr`), the kind asks:
`hone` (`OneFData`: `F` admits the table's one-bell compile, at a bell of the class `OneCls`; the
kind's leaf is then `kindLeafAt_tabOne`) and `hout` (the kind's leaf of a one-bell callee OUTSIDE
the class: asked at no bell, `oneCls_of_states`). -/
theorem sccRet_finW {Cls : Straight (TreapMap mugF) → Prop} {F : FinData} {st0 st : PSt} {b : Bell}
    {COLE : Noun} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (hL : st0.long = st.long)
    (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hin : InSc st.cache.sccs b)
    (hinl : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hagr : AgreeE (envTab st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache)))
    (lv : TableLeaves F st0 st.long st.cache.sccs st.jets COLE
      (nestKindOf F st0 (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun)) (A 0) sof)
    (hone : ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true → OneCls st.long COLE (A 0) b' →
      OneFData F st0 st.long COLE b')
    (hout : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true → ¬ OneCls st.long COLE (A 0) b' →
      KindLeafAt (nestKindOf F st0 (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun))
        (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b') :
    SccRet (Compiler.RKD (sccsNoun st.cache.sccs)
      (nestKindOf F st0 (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun))
      (Compiler.inlSt st.long.code) (fun _ => False))
      (envTab st.long COLE (A 0) sof) st (sccSet st.long.code b) st.cache := by
  exact sccRet_of_leaves sof hg6 hh hFL hcole hin hinl hagr lv ⟨_, _, rfl, fun _ _ h => Or.inl h⟩
    (kindLeaf_finW sof hL hg6 hh hFL hcole lv hone hout) (fun k v h => Or.inr h)
    (fun M _ hf k v hg => Or.inr (hf k v hg))

/-- **WHAT IS LEFT OF `SccFinal` AT ONE PAIR, WITHOUT THE STATE FACTS** (track K57; track K59 split
the two state facts `inl0`, `agree0` off into `FinLeft`, which extends this record): at the state
`st` where `+compile-scc` is asked, for the `sccs.cache` `sc` that `+scc-of` returned, the noun
`COLE` of `call.cole` and a test `sof` the prover picks.  No field speaks of what the pill's
`+compile-scc-in`, `+run` or `+run-shape` return, and none of the cache the state holds: a CHOICE,
TOTALITY statements and MODEL FACTS only.  With the leaf `callees` it is the ONE hypothesis shape of
the reach of the clause `AgreeE` (`RestAll`, `Glue/AgreeReach.lean`). -/
structure FinRest (F : FinData) (st : PSt) (sc : FinMap Bell (FinMap Bell Unit)) (COLE : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop where
  /-- CHOICE of the gate's `sof` (`sofIsTest_envOf`; `rfl` at `sofTest`). -/
  sofIs : ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb
  /-- TOTALITY (M2.4, the leaf `TableLeaves.ans`): the model's compile of a one-bell callee answers
  at the table's environment, with the table's need and sure need. -/
  ans : ∀ b, InSc sc b → doneT st.long b = true → OneAnsT st.long COLE (A 0) b
  /-- MODEL FACT (`OneFData`): `F` admits the table's one-bell compile. -/
  oneF : ∀ b, InSc sc b → doneT st.long b = true → OneFData F st st.long COLE b
  /-- TOTALITY and MODEL FACTS of a loop (`LoopLeft`, track K56: `run` totality; `envIs`, `fdata`
  model facts; `inl` is a theorem since track W2, `inlSt_some`, `may` / `must` since track W7,
  `sweepRunTotal_of_cls`), at the pill's
  `kids` of every rest. -/
  loop : ∀ b, InSc sc b → doneT st.long b = false → ∀ NR CR : Noun,
    LoopLeft F st COLE sof b (kidsL (kidsOf (FinMap.setNoun (sccSet st.long.code b))
      (C (codeNoun flagsOf st.long.code) (C st.jets (callsNoun st.long))) (A 0) (C NR CR)))

/-- **WHAT IS LEFT OF `SccFinal` AT ONE PAIR** (track K57): `FinRest` and the two STATE FACTS.  Both
are THEOREMS at the pairs where the record is asked (track K59, `Glue/AgreeReach.lean`:
`agree0_of_reach` at a reached state, `agree0_of_run` at a `UnaryRun` pair), so `fin_of_rest` and
`cache_of_rest` there take `FinRest` only. -/
structure FinLeft (F : FinData) (st : PSt) (sc : FinMap Bell (FinMap Bell Unit)) (COLE : Noun)
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop extends FinRest F st sc COLE sof where
  /-- STATE FACT: every entry of `inl.cache` is the model's nomm of its key (`inlEnt_of_reach`,
  `inlEnt_of_run`; with `agree0` by one induction, `agree0_of_reach`). -/
  inl0 : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1
  /-- STATE FACT, the same as `GateLeaves.agree0`: the cache the state holds agrees with the table.
  It is a relation of the pill's cache nouns to the table model.  A THEOREM since track K59
  (`agree0_of_reach`, `agree0_of_run`). -/
  agree0 : AgreeE (envTab st.long COLE (A 0) sof) (cuRest (cacheNoun { st.cache with sccs := sc }))

/-- **THE RECORD `TableLeaves` AT A KIND, FROM `FinRest`** (track K58: cut out of `sccFinal_of_m2`,
for `+compile-unary` too; track K59: over the kind `MO0`, was at the kind of `RNest`, and from
`FinRest`, was from `FinLeft`, whose state facts it did not read; so it gives the field `table` of
`GateLeaves` too, at the kind `Noun`): at a state whose `sccs.cache` is `sc` and is `PGood6`, the
leaves `oneOut` and `loop` are `tableLeaves_of_m2`, `ans` is the field, and every bell of `sc` is in
the class `OneCls` (`oneCls_of_states`). -/
theorem leaves_of_rest {F : FinData} {st : PSt} {sc : FinMap Bell (FinMap Bell Unit)} {COLE : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool} {μ : Type} [NestKind μ] (MO0 : μ)
    (hg6 : PGood6 OptTotal { st with cache := { st.cache with sccs := sc } }) (hh : st.hot = A 0)
    (h190 : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (lf : FinRest F st sc COLE sof) :
    TableLeaves F st st.long sc st.jets COLE MO0 (A 0) sof ∧
    ∀ b', InSc sc b' → OneCls st.long COLE (A 0) b' := by
  have hFL : FlagsLoob flagsOf st.long.code :=
    flagsLoob_good { st with cache := { st.cache with sccs := sc } } hg6
  have hT := tableLeaves_of_m2 (st0 := st) (st := { st with cache := { st.cache with sccs := sc } }) F sof
    MO0 rfl hg6 hh hFL h190 lf.sofIs lf.loop
  have hg5 := hg6.good5
  have hkey : ∀ b', InSc sc b' → ∃ e, FinMap.get st.long.code b' = some e := by
    rintro b' ⟨S, hS'⟩
    have hself := (hg5.good4.good3.good2.cache.sccs b' S hS').1
    rw [hg5.sccsIs b' S hS'] at hself
    exact (sccSet_get.1 hself).1
  obtain ⟨lib, hib⟩ := hg5.invB
  exact ⟨{ ans := fun b' hb' hd _ => lf.ans b' hb' hd, oneOut := hT.1, loop := hT.2 }, fun b' hb' =>
    oneCls_of_states hg5.good4.good3.good2.closed hg5.good4.info (trapCalls_of_sites hg5.good4.sites)
      (invB_noAx0 hib) (hkey b' hb')⟩

/-- **THE GATE'S RETURN FROM `FinLeft` AT A MEMBER** (track T1b: the middle of `sccFinal_of_m2`, cut
out for `naryReturns_of_rest` too): at a state `st` whose `sccs.cache` replaced by `sc` is `PGood6`
with `jets-hot = ~`, at a bell `b` with an `sc` entry and the state's `call.cole`: `leaves_of_rest`
at the kind of `RNest` gives `TableLeaves` and the class `OneCls` of every bell of `sc` (so the
kind's leaf outside the class is asked at no bell), and `sccRet_finW` gives `SccRet` of
`+compile-scc-in` on the SCC of `b` at the cache with `sccs := sc`. -/
theorem sccRet_of_left {F : FinData} {st : PSt} {sc : FinMap Bell (FinMap Bell Unit)} {b : Bell} {COLE : Noun}
    {sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool}
    (hg6 : PGood6 OptTotal { st with cache := { st.cache with sccs := sc } }) (hh : st.hot = A 0)
    (h190 : slot? 190 (C st.jets (callsNoun st.long)) = some COLE) (hin : InSc sc b)
    (lf : FinLeft F st sc COLE sof) :
    SccRet (Compiler.RKD (sccsNoun sc)
      (nestKindOf F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun))
      (Compiler.inlSt st.long.code) (fun _ => False))
      (envTab st.long COLE (A 0) sof) { st with cache := { st.cache with sccs := sc } } (sccSet st.long.code b)
      { st.cache with sccs := sc } := by
  obtain ⟨lv, hcls⟩ := leaves_of_rest
    (nestKindOf F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun)) hg6 hh h190
    lf.toFinRest
  exact sccRet_finW (st0 := st) (st := { st with cache := { st.cache with sccs := sc } }) (b := b) sof rfl
    hg6 hh (flagsLoob_good _ hg6) h190 hin lf.inl0 lf.agree0 lv
    (fun b' hb' hd _ => lf.oneF b' hb' hd)
    (fun _ _ _ b' hb' _ hc => absurd (hcls b' hb') hc)

/-- **`SccFinal` FROM THE TABLE'S LEAVES AND THE TOTALITY STATEMENTS** (track K57, aim 1; a theorem
BESIDE the top): at the states of `I` (`PGood6 OptTotal`, `jets-hot = ~`), from `FinLeft` at every
pair where `SccFinal` is asked (a key with no `nary.cache` entry, the `sccs` that `+scc-of`
returned).  The state after `+scc-of` is `PGood6` and its key has an entry (`dire_mid`); the leaves
`oneOut` and `loop` of `TableLeaves` at the kind of `RNest` are `tableLeaves_of_m2`; the gate's
three cases are `sccRet_finW` (through `sccRet_of_left`, T1b), and `sccGate_of_ret` turns the return into `SccGate`.  `FlagsLoob`
is `flagsLoob_good`, `call.cole` is read off the state (`gateCole_of_good`), the kind's leaf
outside the class `OneCls` is asked at no bell (`oneCls_of_states`). -/
theorem sccFinal_of_m2 {Ar : ArmsP} (hAr : Ar.compileScc = compileSccP flagsOf) (hS : Ar.sccOf = sccOfP)
    {F : FinData} {I : PSt → Prop} (hI : ∀ st, I st → PGood6 OptTotal st ∧ st.hot = A 0)
    (hleft : ∀ (st : PSt) b (e : VarEntry FinMap) q, I st → FinMap.get st.long.code b = some e →
      Treap.get st.cache.nary b = none → Ar.sccOf b st.long st.cache.sccs = some q →
      ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE → ∃ sof, FinLeft F st q.2 COLE sof) :
    SccFinal Ar F I :=
  sccFinal_of hAr fun st b e q hi he hn hq => by
    obtain ⟨hg6, hh⟩ := hI st hi
    obtain ⟨hq1, hg6'⟩ := dire_mid hS hg6 he hq
    obtain ⟨-, -, -, -, -, ca, -, -, -, h190⟩ := gateCole_of_good hg6
    obtain ⟨sof, lf⟩ := hleft st b e q hi he hn hq ca h190
    have hb : FinMap.get q.2 b = some q.1 := by
      have hq' := hq
      rw [hS] at hq'
      cases e' : st.cache.sccs.get b with
      | some v =>
        rw [sccOfP_hit e', Option.some.injEq] at hq'
        subst hq'
        exact e'
      | none => exact (sccOfP_miss e' hq').1
    rw [hq1]
    exact sccGate_of_ret (sccRet_of_left hg6' hh h190 ⟨q.1, hb⟩ lf)

/-- **THE FIELD `fin` OF `FinTabOK`** (`SccFinal ArP F fun st => I17 st ∧ X st.long`, word for word)
from `FinLeft` at every pair where it is asked: `sccFinal_of_m2` at the arms `ArP` (read-backs of the
pill) and the states of `I17` (`PGood9`, so `PGood6` and `jets-hot = ~`).  A theorem BESIDE the top:
no hypothesis of `full17_top` reads it. -/
theorem fin_of_m2 {F : FinData} {X : LongB FinMap → Prop}
    (hleft : ∀ (st : PSt) b (e : VarEntry FinMap) q, I17 st ∧ X st.long → FinMap.get st.long.code b = some e →
      Treap.get st.cache.nary b = none → ArP.sccOf b st.long st.cache.sccs = some q →
      ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE → ∃ sof, FinLeft F st q.2 COLE sof) :
    SccFinal ArP F fun st => I17 st ∧ X st.long :=
  sccFinal_of_m2 rfl rfl (fun st hi => ⟨hi.1.2.good8.good7.good6, hi.1.2.hot⟩) hleft

/-! ## The field `cache` (aim 2): from `FinW` pairs to `CacheOKR` -/

/-- **`CacheOKR` OF A CACHE WHOSE NEW PAIRS ARE THE SOFT MODEL'S** (track K57, aim 2; the half
`scc_DOf` has for `+compile-scc`, at any two caches): at a state of `J`, if every straight of the
new `mono.cache` is an old one or the reference's up to `SameO` (`hmono`), and every straight of the
new `nary.cache` is an old one or `finishLFCS2` at data `F` admits (`hnary`: the right disjunct of
`SccFinal.nary`, the noun-free form of `FinW`), then `CacheOKR` at `refS D` moves from the old cache
to the new one, given `D` is the fixed point of `F` (`DFix`) and the soft model agrees with the ring
reference (`SoftAgree`), BOTH AT `J`.  The pairs of `FinW` are `softR D` by `DFix` (the four lines
of `sccWrites_softR`), then `writesLe_softR`. -/
theorem cacheOKR_of_writes {Ar : ArmsP} {D : CompData FinMap (TreapMap mugF) Noun Noun} {F : FinData}
    {J : PSt → Prop} (hD : DFix D F J) (hE : SoftAgree Ar D J) {st : PSt} (hj : J st)
    {c c' : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hmono : ∀ b s, Treap.get c'.mono b = some s → Treap.get c.mono b = some s ∨
      ∃ s', refS D st.long st.jets st.hot b true = some s' ∧ SameO Ar s s')
    (hnary : ∀ b' s, Treap.get c'.nary b' = some s → Treap.get c.nary b' = some s ∨
      ∃ env nm ord pes cape data, F st b' env nm ord pes ∧ b'.less = Sock.mk cape data ∧
        (realOf st.long.code b').isSome ∧
        Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b', np)) = some s)
    (hok : CacheOKR Ar (refS D) st.long st.jets st.hot c) : CacheOKR Ar (refS D) st.long st.jets st.hot c' := by
  refine ⟨fun b s h => ?_, fun b' s h => ?_⟩
  · rcases hmono b s h with h1 | h1
    · exact hok.1 b s h1
    · exact h1
  · rcases hnary b' s h with h1 | ⟨env, nm, ord, pes, cape, data, hf, hl, hr, hfin⟩
    · exact hok.2 b' s h1
    · refine writesLe_softR hE st b' s hj ?_
      have e := hD st b' env nm ord pes cape data hj hf hl
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
      simp only [softR, Bool.false_eq_true, if_false, hl, hx, Option.bind_some]
      exact e.trans hfin

/-- **THE PILL LINK THE FIELD `cache` READS** (named by track K57; A THEOREM since track K58,
`unaryWrites_of_left`): at a pair where the field `cache` of `FinTabOK` is asked, the cache
`+compile-unary` returns holds, in `mono.cache`, old straights or the reference's up to `SameO`, and
in `nary.cache` old straights or `finishLFCS2` at data `F` admits.  (`+compile-unary` writes no
`mono.cache` entry at all, `unaryNest_of_leaves`: the poke writes the key's mono form after it, so
the right disjunct of the `mono` half is never taken.) -/
def UnaryWrites (T : FinTab) (F : FinData) (X : LongB FinMap → Prop) : Prop :=
  ∀ (st : PSt) b (e : VarEntry FinMap) r, X st.long → PGood6 OptTotal st → st.hot = A 0 →
    UnaryRun ArP st b → FinMap.get st.long.code b = some e →
    ArP.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
    (∀ b' s, Treap.get r.2.mono b' = some s → Treap.get st.cache.mono b' = some s ∨
      ∃ s', refS (DOf T) st.long st.jets st.hot b' true = some s' ∧ SameO ArP s s') ∧
    ∀ b' s, Treap.get r.2.nary b' = some s → Treap.get st.cache.nary b' = some s ∨
      ∃ env nm ord pes cape data, F st b' env nm ord pes ∧ b'.less = Sock.mk cape data ∧
        (realOf st.long.code b').isSome ∧
        Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
          (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b', np)) = some s

/-- **THE FIELD `cache` OF `FinTabOK`** (word for word) from the link `UnaryWrites`, `DFix` and
`SoftAgree` at a state predicate `J`, and `hJ`: `J` holds at the pairs where the field is asked.
NOTE ON `J`: the fields `fix` and `agree` of `FinTabOK` (so `dFix_DOf`) are stated at the states of
`I17`, and a pair of the field `cache` is a `UnaryRun` pair, whose state is NOT a state of `I17` (the
state after `+scc-of`, or the mid state of a `%full` poke): `hJ` at `J := fun st => I17 st ∧ X st.long`
is not available, so the route "then `dFix_DOf` / `hT.agree` as `scc_DOf`" needs `fix` and `agree`
at the `UnaryRun` states (report, section 3). -/
theorem cache_of_writes {T : FinTab} {F : FinData} {X : LongB FinMap → Prop} {J : PSt → Prop}
    (hD : DFix (DOf T) F J) (hE : SoftAgree ArP (DOf T) J)
    (hJ : ∀ (st : PSt) b, X st.long → PGood6 OptTotal st → st.hot = A 0 → UnaryRun ArP st b → J st)
    (hW : UnaryWrites T F X) :
    ∀ (st : PSt) b (e : VarEntry FinMap) r, X st.long → PGood6 OptTotal st → st.hot = A 0 →
      UnaryRun ArP st b → FinMap.get st.long.code b = some e →
      ArP.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot st.cache →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot r.2 :=
  fun st b e r hX hg hh hrun he hr hok =>
    cacheOKR_of_writes hD hE (hJ st b hX hg hh hrun) (hW st b e r hX hg hh hrun he hr).1
      (hW st b e r hX hg hh hrun he hr).2 hok

/-- The statement of `cache_of_writes` IS the field `cache` of `FinTabOK` (a record with that field
takes it as it stands). -/
example {T : FinTab} {F : FinData} {FM : MonoClassH} {FN : NaryClass} {X : LongB FinMap → Prop}
    (hT : FinTabOK T F FM FN X) :
    ∀ (st : PSt) b (e : VarEntry FinMap) r, X st.long → PGood6 OptTotal st → st.hot = A 0 →
      UnaryRun ArP st b → FinMap.get st.long.code b = some e →
      ArP.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot st.cache →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot r.2 := hT.cache

/-- **WHAT `+compile-unary` WRITES INTO THE CACHES, FROM THE LEAVES OF THE TABLE** (track K58, aim 1):
at a key `b` of a `PGood6` state `st` with `jets-hot = ~` that has its `sccs.cache` entry, the cache
`+compile-unary` returns has the `mono.cache` of the state, and every pair of its `nary.cache` is a
pair of the state's or a `FinW F st0` (`st0` has the table of `st`).  The gate `+compile-scc-in` on
the key's SCC is `sccRet_finW`; the mono run `+run` that follows (its `+callee-need` compiles the
callees' SCCs) is `unaryCache_of_parts` at the kind `nestKindOf F st0 NARY MONO`, with the tower and
the kind's leaves of `tower_of_leaves`, the decode of the gate's map and the field `callees` of
`gateCallees_of_ret`.  Premises beyond those of `sccRet_finW`: `he` (the key's entry) and `hneed`
(the leaf `callees` of `GateLeaves`: each callee whose need the mono run reads has a need in the
table; a fact of the table model). -/
theorem unaryNest_of_leaves {Cls : Straight (TreapMap mugF) → Prop} {F : FinData} {st0 st : PSt}
    {b : Bell} {e : VarEntry FinMap} {COLE : Noun} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hL : st0.long = st.long) (hg6 : PGood6 Cls st) (hh : st.hot = A 0) (hFL : FlagsLoob flagsOf st.long.code)
    (he : FinMap.get st.long.code b = some e)
    (hcole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE)
    (hin : InSc st.cache.sccs b)
    (hinl : Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hagr : AgreeE (envTab st.long COLE (A 0) sof) (cuRest (cacheNoun st.cache)))
    (lv : TableLeaves F st0 st.long st.cache.sccs st.jets COLE
      (nestKindOf F st0 (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun)) (A 0) sof)
    (hone : ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true → OneCls st.long COLE (A 0) b' →
      OneFData F st0 st.long COLE b')
    (hout : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
      ∀ b', InSc st.cache.sccs b' → doneT st.long b' = true → ¬ OneCls st.long COLE (A 0) b' →
      KindLeafAt (nestKindOf F st0 (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun))
        (envTab st.long COLE (A 0) sof) (sccsNoun st.cache.sccs) (codeNoun flagsOf st.long.code) st.jets
        (callsNoun st.long) (A 0) (Compiler.inlSt st.long.code) (Above ht (ht b'.toNoun)) b')
    (hneed : ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
      ∃ nb, (envTab st.long COLE (A 0) sof).need b' = some nb)
    {r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (hr : compileUnaryP flagsOf b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r) :
    r.2.mono.toNoun Straight.toNoun = st.cache.mono.toNoun Straight.toNoun ∧
    ∀ k v, Get (r.2.nary.toNoun Straight.toNoun) k v →
      Get (st.cache.nary.toNoun Straight.toNoun) k v ∨ FinW F st0 k v := by
  have hg5 := hg6.good5
  have hkl := kindLeaf_finW sof hL hg6 hh hFL hcole lv hone hout
  obtain ⟨NM, CA, hretn, hrkd, hagr', hmem, hmM, hsubN⟩ :=
    sccRet_finW (b := b) sof hL hg6 hh hFL hcole hin hinl hagr lv hone hout
  have hcsi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun (sccSet st.long.code b)) (codeNoun flagsOf st.long.code)
      (C st.jets (callsNoun st.long)) st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA) := by
    rw [cu_csi_eq]
    exact hretn
  have hrest := hrkd.1.1
  have hdec := hrkd.2
  obtain ⟨NR, REST, hc, hw⟩ := hrkd.2
  have hc' : CA = C NR (C (st.cache.mono.toNoun Straight.toNoun) REST) := hc
  subst hc'
  have hNR : IsMap mugF NR := by
    obtain ⟨-, NR1, MO, SC, INL, SU, hc1, hNR, -, -, -⟩ := hagr'
    have hc1' : C NR (C (st.cache.mono.toNoun Straight.toNoun) REST) = cacheN NR1 MO SC INL SU := hc1
    simp only [cacheN, Noun.cell.injEq] at hc1'
    obtain ⟨rfl, -⟩ := hc1'
    exact hNR
  obtain ⟨mN, rfl⟩ := strMap_of_pairs hNR fun k v hg => by
    rcases hw k v hg with h1 | ⟨b', -, -, -, -, -, -, s, hk', hv', -⟩
    · obtain ⟨b', s, -, hk', hv'⟩ := (FinMap.get_toNoun _ _ _ _).1 h1
      exact ⟨b', s, hk', hv'⟩
    · exact ⟨b', s, hk', hv'⟩
  obtain ⟨hnm, hcal⟩ := gateCallees_of_ret (mN := mN) hg5 he hin hneed hagr' hmem hmM hsubN (by simp [nock_exec])
  obtain ⟨ht, hR, hS⟩ := heights_good5 hg5
  obtain ⟨htab, -, hleaf⟩ := tower_of_leaves sof hg6 hh hFL hcole lv hkl (fun k v h => Or.inr h)
    (fun M _ hf k v hg => Or.inr (hf k v hg)) hR hS
  have hcl : cond e.nomm.noHint (DirOk e.nomm) (HintOkM e.nomm) = true := by
    obtain ⟨lib, hI⟩ := hg5.invB
    exact cls_of_noAx0 (invB_noAx0 hI b e he)
  have hmeans : ∀ b' ∈ meanBells e.nomm, ∃ c, Compiler.codeOf (codeNoun flagsOf st.long.code) b' = some c :=
    fun b' hb' => codeOf_key hFL
      ((hg5.good4.good3.good2.closed b e he).1 b' (trapCalls_of_sites hg5.good4.sites b e he b' (meanBells_sub _ b' hb')))
  have hp := unaryCache_of_parts
    (MO0 := nestKindOf F st0 (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun))
    (inl := Compiler.inlSt st.long.code) (D := InSc st.cache.sccs) hg6 hh hFL he hcole hcsi hagr' hrest hdec hcl
    (fun _ => hmeans) (codeAna_of_good hg5) hS (by rw [hh]; exact htab) (by rw [hh]; exact hleaf) hcal hr
  obtain ⟨NR', REST', hc2, hw2⟩ := hp.2.2
  simp only [cacheNoun, Noun.cell.injEq] at hc2
  obtain ⟨e1, e2, -⟩ := hc2
  rw [e1]
  exact ⟨e2, hw2⟩

/-- **THE LINK `UnaryWrites` IS A THEOREM** (track K58, aim 1; BESIDE the top): from `FinLeft` (the
record under `fin_of_m2`) at the `UnaryRun` pairs, at the state's own `sccs.cache`, and the leaf
`callees` of `GateLeaves` there.  No premise speaks of what the pill's `+compile-unary`,
`+compile-scc-in`, `+run` or `+callee-need` return.  The `mono` half takes the left disjunct at
every entry (`+compile-unary` keeps `mono.cache`), so the statement holds at every table `T`. -/
theorem unaryWrites_of_left {T : FinTab} {F : FinData} {X : LongB FinMap → Prop}
    (hleft : ∀ (st : PSt) b (e : VarEntry FinMap), X st.long → PGood6 OptTotal st → st.hot = A 0 →
      UnaryRun ArP st b → FinMap.get st.long.code b = some e →
      ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
      ∃ sof, FinLeft F st st.cache.sccs COLE sof ∧
        ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
          ∃ nb, (envTab st.long COLE (A 0) sof).need b' = some nb) : UnaryWrites T F X := by
  intro st b e r hx hg6 hh hw he hr
  obtain ⟨-, -, -, -, -, ca, -, -, -, h190⟩ := gateCole_of_good hg6
  obtain ⟨sof, lf, hneed⟩ := hleft st b e hx hg6 hh hw he ca h190
  obtain ⟨lv, hcls⟩ := leaves_of_rest (st := st) (sc := st.cache.sccs)
    (nestKindOf F st (st.cache.nary.toNoun Straight.toNoun) (st.cache.mono.toNoun Straight.toNoun)) hg6 hh h190
    lf.toFinRest
  have hn := unaryNest_of_leaves (st0 := st) sof rfl hg6 hh (flagsLoob_good st hg6) he h190 (inSc_of_run hw)
    lf.inl0 lf.agree0 lv (fun b' hb' hd _ => lf.oneF b' hb' hd)
    (fun _ _ _ b' hb' _ hc => absurd (hcls b' hb') hc) hneed hr
  obtain ⟨hm, hnr⟩ := writes_of_nouns hn.1 hn.2
  exact ⟨fun b' s h => Or.inl (hm b' s h), hnr⟩

/-- **THE FIELD `cache` OF `FinTabOK`** (word for word) with no premise that is a link of a compiler
function: `cache_of_writes` on `unaryWrites_of_left`.  Left: `hleft` (`FinLeft` and `callees` at the
`UnaryRun` pairs: `agree0`, state facts, totality statements, model facts), `hD` and `hE` (model
facts) at a state predicate `J`, and `hJ` (`J` at the `UnaryRun` pairs). -/
theorem cache_of_left {T : FinTab} {F : FinData} {X : LongB FinMap → Prop} {J : PSt → Prop}
    (hD : DFix (DOf T) F J) (hE : SoftAgree ArP (DOf T) J)
    (hJ : ∀ (st : PSt) b, X st.long → PGood6 OptTotal st → st.hot = A 0 → UnaryRun ArP st b → J st)
    (hleft : ∀ (st : PSt) b (e : VarEntry FinMap), X st.long → PGood6 OptTotal st → st.hot = A 0 →
      UnaryRun ArP st b → FinMap.get st.long.code b = some e →
      ∀ COLE, slot? 190 (C st.jets (callsNoun st.long)) = some COLE →
      ∃ sof, FinLeft F st st.cache.sccs COLE sof ∧
        ∀ b' ∈ cond e.nomm.noHint (keyBells e.nomm) (hintKeyBells e.nomm),
          ∃ nb, (envTab st.long COLE (A 0) sof).need b' = some nb) :
    ∀ (st : PSt) b (e : VarEntry FinMap) r, X st.long → PGood6 OptTotal st → st.hot = A 0 →
      UnaryRun ArP st b → FinMap.get st.long.code b = some e →
      ArP.compileUnary b (sccSet st.long.code b) st.long st.jets st.hot st.cache = some r →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot st.cache →
      CacheOKR ArP (refS (DOf T)) st.long st.jets st.hot r.2 :=
  cache_of_writes hD hE hJ (unaryWrites_of_left (T := T) hleft)

/-! ## `inl0` at the reached states (track K58, aim 2) and the field `means` -/

/-- **EVERY ENTRY OF `inl.cache` OF A REACHED STATE IS THE MODEL'S NOMM OF ITS KEY** (track K58: the
state fact `FinLeft.inl0` at the states of `I17`).  NO CLAUSE AND NO KEEPER IS MISSING: the clause
`InlEnt (inlSt ..)` is carried through every poke by `reachInl_of` (track N4: the start has no
entry; `%full` by `inl_full_stepK` on the gate's keeper `unaryInl_of_gate8` and the table growth
`inlEnt_mid`; `%fast` keeps the cache or empties `inl.cache`; `%dire` by the gate's keeper at both
flags), which gives it of SOME state with the reached core; `enc_inj` makes that state this one.
What `reachInl_of` takes is the gate record at the `UnaryRun` pairs that already have the clause
(`hGR`), `DireParts` and `SpRestReach`: hypotheses and theorems of the top, no new one. -/
theorem inlEnt_of_reach {Ar : ArmsP} {env : Env Noun} {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool}
    {fold frozen : Bool} {bf : BEnv FinMap → Nat} (hR : Route14 Ar env jet fold frozen bf)
    (hGR : GateRest8All flagsOf OptTotal fun st b =>
      UnaryRun Ar st b ∧ Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1)
    (hFL : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
    (hD : DireParts Ar) (hS : SpRestReach Ar) {st : PSt} (h : PokeReach (enc flagsOf st)) :
    Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 := by
  obtain ⟨st', ⟨-, hI⟩, he⟩ := reachInl_of hR hGR hFL hD hS _ h
  obtain rfl := enc_inj flagsOf _ _ he
  exact hI

/-- **`inl0` at a state of `I17` under the hypotheses of the top** (`hD`, `hT`; `hS` is a theorem
there, `spRestReach_of_leaves`): `inlEnt_of_reach` at `route17` and `hT.env`. -/
theorem inl0_of_top {T : FinTab} {F : FinData} {FM : MonoClassH} {FN : NaryClass} (hD : DireParts ArP)
    (hS : SpRestReach ArP) (hT : FinTabOK T F FM FN (TabReach ArP)) {st : PSt} (hi : I17 st) :
    Compiler.InlEnt (Compiler.inlSt st.long.code) st.cache.rest.1 :=
  inlEnt_of_reach route17 (fun st b e COLE hw => gateRest8All_of_finTab hT st b e COLE hw.1) flagsLoob_good hD hS
    hi.1.1

/-- **THE FIELD `means` OF `FinTabOK` IS A STATE FACT OF `PGood6`** (track K58, aim 4; K56 1.6: "follows
from proved lemmas, not wired"): `PGood4.sites` with `trapCalls_of_sites` and
`Comp.meanBells_sub_trap`.  The field asks it at a `PGood6` state, so it is no independent
hypothesis of the top (its removal from the record is not this track's). -/
theorem meanCalls_of_good {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood6 Cls st) :
    MeanCalls st.long.code :=
  fun b e hb c hc => trapCalls_of_sites hg.good5.good4.sites b e hb c (Comp.meanBells_sub_trap _ _ hc)

#check @cacheOKR_of_writes
#check @UnaryWrites
#check @cache_of_writes
#print axioms cacheOKR_of_writes
#print axioms cache_of_writes
-- the statements this track changed or added in `Glue/GateTableLeaves.lean`, `Glue/LeavesOfM2.lean`, `Glue/OneStatTab.lean`
#check @TableLeaves
#check @GateLeaves
#check @oneTab_facts
#check @oneCalleeS_tab
#check @oneCalleeS_of_leaves
#check @table_of_leaves
#check @oneS_csi
#check @kindLeafAt_oneRun
#check @sccRet_of_oneCalleeS
#check @gateSt_good
#check @kindLeafAt_tabOne
#check @sccRet_of_leaves
#check @gateRestAt_of_leaves
#check @oneOut_of_m2
#check @tableLeaves_of_m2
#print axioms oneS_csi
#print axioms kindLeafAt_oneRun
#print axioms sccRet_of_oneCalleeS
#print axioms gateSt_good
#print axioms kindLeafAt_tabOne
#print axioms sccRet_of_leaves
#print axioms gateRestAt_of_leaves
#print axioms tableLeaves_of_m2
#check @sccGate_of_ret
#check @OneFData
#check @sccRet_finW
#check @FinLeft
#check @sccFinal_of_m2
#check @fin_of_m2
#print axioms sccGate_of_ret
#print axioms sccRet_finW
#print axioms sccFinal_of_m2
#print axioms fin_of_m2
-- track K58
#check @kindLeaf_finW
#check @FinRest
#check @leaves_of_rest
#check @unaryNest_of_leaves
#check @unaryWrites_of_left
#check @cache_of_left
#check @writes_of_nouns
#check @tower_of_leaves
#check @gateCallees_of_ret
#check @Compiler.cu_gate_dir_kind
#check @Compiler.cu_gate_hint_kind
#check @Compiler.cu_gate_dir_sccDS
#check @Compiler.cu_gate_hint_sccDS
#print axioms unaryNest_of_leaves
#print axioms unaryWrites_of_left
#print axioms cache_of_left
#print axioms sccFinal_of
#print axioms Compiler.cu_gate_dir_sccDS
#print axioms Compiler.cu_gate_hint_sccDS
#check @inlEnt_of_reach
#check @inl0_of_top
#check @meanCalls_of_good
#print axioms inlEnt_of_reach
#print axioms inl0_of_top
#print axioms meanCalls_of_good

end Glue
end SkaModel
end Formalization
