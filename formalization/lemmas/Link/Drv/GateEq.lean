import lemmas.Link.Gate.GateLink
import lemmas.Link.Fast.OptL
import lemmas.Link.Drv.NaryInst
import lemmas.Link.Drv.MonoInst
import lemmas.Link.Drv.BodyPill
import lemmas.Link.Drv.MemT3
import lemmas.Link.Drv.ManyParts
import lemmas.Link.Drv.ManySw
import lemmas.Link.Drv.ManyFin
import lemmas.Link.State.ColeRing
import lemmas.Link.State.ColeRingGate

/-!
# `+compiled-mono` and `+compiled-nary` at the pill's core, against the poke's model (track DRV, run seven)

Track GATE's top `Link.Gate.fullTopC` takes the links of the two arms as the statements `Gate.MonoL` and
`Gate.NaryL` (`lemmas/Link/Gate/GateLink.lean`): at a state with the invariant, after `+scc-of` of the bell wrote
`sccs.cache`, the Nock of the arm on the core `[corB6 state corLib]` returns the noun of what the model's
`compiledMono` / `compiledNary` returns.  This file ends in

* **`naryL : NaryBodyL → Ring.NaryLR`**,
* **`monoL : MonoTrapL → Ring.MonoLR`** (`Ring.NaryLR`, `Ring.MonoLR` of `lemmas/Link/State/ColeRingGate.lean`
  are the texts of `Gate.NaryL`, `Gate.MonoL` under one more antecedent, `ColeRing s.jets.cole`: every value of
  `call.cole.jets` of the state is the noun of a ring; track RING proves it at every state the top meets, as a
  clause of the top's invariant `Top.KPR`),
* **`fullTopD : Gate.SkaPokeL → MonoTrapL → NaryBodyL → Fast.OptCoreOK → Ska.Full`**: track RING's top
  `Ring.fullTopC3R'` (track FAST's `Fast.fullTopC3'` on the invariant `Top.KPR`) with the two put in;
* **`naryBodyL_of : NaryPartsL → NaryBodyL`** and **`fullTopParts : Gate.SkaPokeL → MonoTrapL → NaryPartsL →
  Fast.OptCoreOK → Ska.Full`** (a corollary on a WORKING CUT, not the top: the top stays on `NaryBodyL`,
  `fullTopD`; see its doc line): `BodyLink` at the call from its open parts (`NaryParts`: the callee links T2 to T5
  of `member`, the text `HRS` of the gate of `+run-shape`), by `bodyLink_drv`, under the antecedent
  `ColeRing s.jets.cole` of `NaryBodyL` (a theorem of the top's invariant, `Top.KPR`); the three member steps
  of a class that is not alone are `manyMay_drv`,
  `manySw_drv` (`ManySw.lean`) and `manyFin_drv` (`ManyFin.lean`, track DRF).  PAID between the two: T1 (`t1_drv`), the leaf, `ClassLaws` on the pill, the Nock's steps
  between the member steps, the body of a class alone up to T2 to T5, "a bell with code has flags" (`InvX.flags`)
  and "the root has code" (`nary_sides`: the model's arm returned a straight of `b` at a miss).

THE OPEN HYPOTHESES, one for each arm, both asked under the miss of the cache only and at the state of the call,
and both (with `NaryPartsL`, `NaryPartsAtL`) under the antecedent `ColeRing s.jets.cole` right after the two
invariants (track RING, 2026-12-24: the four statements got WEAKER by it, nothing else in them changed), and under
the antecedent `FlagsIn s.jets.flags s.long.code` right after it (track RING, run two: a bell with flags has code,
`lemmas/Link/State/FlagsIn.lean`; binder `hF` in the proofs; supplied by `Ring.pokeLinkCoreR_of` from `OkX` of the
poke's state, at a `%full` behind the scan; the four statements got WEAKER again):

* `NaryBodyL`: `BodyLink` of the closing induction of `+compile-scc` (the Nock of the body of `+compile-scc-in`
  and of the leaf of a callee, `lemmas/Link/Drv/BodyInv.lean`), at the class that `+scc-of` returned, where the
  model's arm `sccArmX` returned;
* `MonoTrapL`: the trap of `+compile-unary` returns the noun of the product of the model's arm `unaryArmX`.

PAID HERE, none of it left as a hypothesis:

* the context: the core `[corB6 state corLib]` fits what the bells of the two gates know of their context
  (`nary_ctx_den`, `mono_ctx_den`), the library and the driver's core under `corLib` (`Gate.lib_l2`,
  `Gate.lib_drvK`), `code`, `jets`, `calls` of `long-ska` (`longNoun_code`, `longNoun_jets`, `longNoun_calls`);
* the formulas: `Gate.naryFol`, `Gate.monoFol` are the formulas of the rows of table `Drv` (kernel);
* the model's equations: `compiledNary AP` is the match on `sccArmX sccFuelX (sccCFuelX sccFuelX)` that
  `compiledNary_arm` is stated on, `compiledMono AP` is `compiledMonoM` at the product of `unaryArmX`;
* the ten side conditions of `compiledNary_arm`: `InvB`, `CallsCover`, `CallsIn`, `InlInv` (fields of `InvX`),
  `WholeX`, `SureDom` (`InvXW`), and `SccsOK` after `+scc-of`, the class of the head `func` of the set's members,
  `func`'s entry of `sccs.cache` (`Total.sccArmF_keeps`); "the bell has code" from the model returning
  (`Total.sccArmX_keys`, the argument of `Total.stepKeepsD`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Pill
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- The library of the section is the pill's, in this file only (as in `GateLink.lean`). -/
local instance libAtE : LibAt libP := ⟨⟩

/-! ## The open hypotheses -/

/-- **(OPEN, `+compile-scc`) `BodyLink` at the call of the gate**: at a state with the invariant, after `+scc-of`
of `b` returned the class `q.1` and wrote `q.2`, at a miss of `nary.cache`, where the model's arm `sccArmX`
returned a straight of `b`: the Nock of the body of `+compile-scc-in` and of the leaf of a callee follow the closing induction, at
the nouns of the bridge (`code`, `jets`, `calls` of `Frame.longNoun`, the empty `jets-hot`), at the head `func` of
the members of the class. -/
def NaryBodyL : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    Formalization.SkaModel.Total.ColeRing s.jets.cole →
    Formalization.SkaModel.Total.FlagsIn s.jets.flags s.long.code →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell), (tapKeys q.1).head? = some func →
    Treap.get s.cache.nary b = none →
    ∀ u, sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache = some u →
    ∀ s0 : Straight TM, Treap.get u.1 b = some s0 →
    ∀ U, B1Ctx (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) U func →
      CacheLe [] (cacheOf (wsccs s q.2).cache) U →
      BodyLink (coX q.2) (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
        (ordX sccFuelX s.long s.jets q.2 q.1) (cacheOf (wsccs s q.2).cache) U func
        (InlJ (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) q.2)
        (NSccX (StepQ (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
            (ordX sccFuelX s.long s.jets q.2 q.1) ((Treap.tap s.long.code).length + 1)) libP
          (Gen.Drv.st.env Gen.Drv.«s6/compile-scc-in/$».row.f)
          (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long))) (A 0) drvK q.2)
        (NLeafX (StepQ (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
            (ordX sccFuelX s.long s.jets q.2 q.1) ((Treap.tap s.long.code).length + 1)) libP
          (Gen.Drv.st.env Gen.Drv.«s6/comp/$/callee-compiled/$».row.f)
          (den Gen.Drv.st Gen.Drv.callee_compiled_ctxK) (callsNoun s.long) drvK
          (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long))) (A 0) q.2)

/-- **(OPEN, `+compile-unary`) the trap of `+compile-unary` at the call of the gate**: at a state with the
invariant, after `+scc-of` of `b`, at a miss of `mono.cache`, where the model's arm `unaryArmX` returned
`[[s n] cT]`: the trap, on the sample `[b scc [code jets calls] jets-hot cache]` of the bridge, returns the noun
of that product. -/
def MonoTrapL : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    Formalization.SkaModel.Total.ColeRing s.jets.cole →
    Formalization.SkaModel.Total.FlagsIn s.jets.flags s.long.code →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun), Treap.get s.cache.mono b = none →
    ∀ w, unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache = some w →
      minkR libP (A 0) [] (C cuTrapBat
        (C (C b.toNoun (C (FinMap.setNoun q.1)
            (C (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
              (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
          (C (cuFolOf cuTrapBat)
            (C (C b.toNoun (C (FinMap.setNoun q.1)
                (C (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
                  (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
              drvK)))) cuTrapBat =
        some (Tone.zero (C (C (Straight.toNoun w.1.1) (FinMap.toNoun Straight.toNoun w.1.2)) (cacheNoun w.2)))

/-! ## The context of the two gates -/

theorem naryFol_eq : naryFol = Gen.Drv.st.env Gen.Drv.«s3/compiled-nary/$».row.f := by
  rw [Gen.Drv.compiled_nary_fol]
  unfold naryFol plainBody naryA
  kernel_rfl

theorem monoFol_eq : monoFol = Gen.Drv.st.env Gen.Drv.«s3/compiled-mono/$».row.f := by
  rw [Gen.Drv.compiled_mono_fol]
  unfold monoFol plainBody monoA
  kernel_rfl

theorem nary_ctxK_eq : Gen.Drv.compiled_nary_ctxK = Gen.Drv.k377 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- The core `[corB6 state corLib]` fits what the bell of `+compiled-nary` knows of the context of its gate, for
every noun in the place of the state. -/
theorem nary_ctx_den (sn : Noun) : den Gen.Drv.st Gen.Drv.compiled_nary_ctxK (C corB6 (C sn corLib)) := by
  rw [nary_ctxK_eq]
  refine den_cellI ?_ (den_cellI trivial ?_)
  · den_fitH
  · den_fitH

theorem longNoun_code (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 14 (longNoun L j pend) = some (codeNoun j.flags L.code) := by
  simp [longNoun, nock_exec]

theorem longNoun_jets (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 2 (longNoun L j pend) = some (jetsNoun j pend) := by
  simp [longNoun, nock_exec]

/-! ## `+compiled-nary` -/

/-- **(G6) THE LINK OF `+compiled-nary`**, under `BodyLink` of the closing induction at the call. -/
theorem naryL (HB : NaryBodyL) : Ring.NaryLR := by
  unfold Ring.NaryLR
  intro s hW hN hR hF b q hq pend r hr
  have hJ := hN.inv.inv.inv
  have hctx := nary_ctx_den (C (A 0) (C (longNoun s.long s.jets pend) (C (A 0) (cacheNoun (wsccs s q.2).cache))))
  rw [naryFol_eq]
  refine nock_of_minkR (lib := libP) (t := []) ?_
  unfold compiledNary at hr
  cases hg : Treap.get s.cache.nary b with
  | some s0 =>
    have hg' : Treap.get (wsccs s q.2).cache.nary b = some s0 := hg
    simp only [hg'] at hr
    refine compiledNary_drv libP (wsccs s q.2).cache (wsccs s q.2).cache
      (Treap.empty : FinMap Bell (Straight TM)) q.1 b hctx lib_l2 lib_drvK (longNoun_code _ _ _)
      (longNoun_jets _ _ _) (longNoun_calls _ _ _) (fun h0 => ?_) r ?_ (A 0) []
    · rw [hg'] at h0
      cases h0
    · simp only [compiledNaryM, hg']
      exact hr
  | none =>
    have hg' : Treap.get (wsccs s q.2).cache.nary b = none := hg
    simp only [hg'] at hr
    have hr' : (sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache).bind
        (fun u => (Treap.get u.1 b).map fun s1 => (s1, u.2)) = some r := hr
    obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hr'
    obtain ⟨s0, hs0, -⟩ := Option.map_eq_some_iff.mp hp0
    -- the set that `+scc-of` hands back is the class of the bell, code or no code
    have hscc0 : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b := by
      cases hgs : Treap.get s.cache.sccs b with
      | some sc0 =>
        have e : q = (sc0, s.cache.sccs) := by
          unfold sccArmF at hq
          simp only [hgs, Option.some.injEq] at hq
          exact hq.symm
        subst e
        exact hJ.sccs.cls b sc0 hgs
      | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hgs hq).1
    have hT0 : SccT s.long.code (sccX sccFuelX s.long s.cache.sccs q.1) :=
      sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc0
    have hinl1 : InlInv s.long s.jets (wsccs s q.2).cache.rest.inl := hJ.inl
    -- the bell has code: the model's arm returned a straight of it at a miss
    have hbc : ∃ e, Treap.get s.long.code b = some e := by
      obtain ⟨k1, k2⟩ := sccArmX_keys (c := (wsccs s q.2).cache) hinl1 hT0 hu
      rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
      · cases hs1.symm.trans hg'
      · exact hc
    obtain ⟨hS', hcls, -, h4⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
    -- the head of the members of the class
    have hbm : b ∈ tapKeys q.1 := by
      have hb1 : Treap.has q.1 b = true := (hcls b).mpr ⟨CReach.refl b, CReach.refl b⟩
      unfold Treap.has at hb1
      cases hgb : Treap.get q.1 b with
      | none => simp [hgb] at hb1
      | some v => exact (mem_tapKeys q.1 b).mpr ⟨v, hgb⟩
    obtain ⟨func, hh⟩ : ∃ func, (tapKeys q.1).head? = some func := by
      cases hl : tapKeys q.1 with
      | nil => rw [hl] at hbm; cases hbm
      | cons x l => exact ⟨x, rfl⟩
    have hfm : func ∈ tapKeys q.1 := List.mem_of_mem_head? hh
    have hfc : CReach s.long.code b func ∧ CReach s.long.code func b := by
      obtain ⟨v, hv⟩ := (mem_tapKeys q.1 func).mp hfm
      exact (hcls func).mp (by unfold Treap.has; simp [hv])
    have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func :=
      fun x => ⟨fun hx => ⟨hfc.2.trans ((hcls x).mp hx).1, ((hcls x).mp hx).2.trans hfc.1⟩,
        fun hx => (hcls x).mpr ⟨hfc.1.trans hx.1, hx.2.trans hfc.2⟩⟩
    have hkey : Treap.get q.2 func = some q.1 := by
      cases hgf : Treap.get q.2 func with
      | none => exact absurd hgf (h4 func hfc.1)
      | some sf =>
        have e : sf = q.1 := set_ext (fun y => by rw [hS'.cls func sf hgf y, hscc y])
        rw [e]
    refine compiledNary_arm (lib := libP) (L := s.long) (j := s.jets) (c := (wsccs s q.2).cache) (scc := q.1)
      (func := func) (b := b) (fC := sccCFuelX sccFuelX) (h := s.hot) hJ.scan.invB hJ.cover hJ.callsIn hS' hscc
      hinl1 hW.whole hW.dom hh hkey hctx lib_l2 lib_drvK (longNoun_code _ _ _) (longNoun_jets _ _ _)
      (longNoun_calls _ _ _) (fun _ U hU hle => HB s hW hN hR hF b q hq pend func hh hg u hu s0 hs0 U hU hle) r ?_ (A 0) []
    simp only [hg']
    exact hr'

/-! ## `+compiled-mono` -/

theorem mono_ctxK_eq : Gen.Drv.compiled_mono_ctxK = Gen.Drv.k479 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- The core `[corB6 state corLib]` fits what the bell of `+compiled-mono` knows of the context of its gate. -/
theorem mono_ctx_den (sn : Noun) : den Gen.Drv.st Gen.Drv.compiled_mono_ctxK (C corB6 (C sn corLib)) := by
  rw [mono_ctxK_eq]
  refine den_cellI ?_ (den_cellI trivial ?_)
  · den_fitH
  · den_fitH

/-- **(G5) THE LINK OF `+compiled-mono`**, under the trap of `+compile-unary` at the call. -/
theorem monoL (HT : MonoTrapL) : Ring.MonoLR := by
  unfold Ring.MonoLR
  intro s hW hN hR hF b q hq pend r hr
  have hctx := mono_ctx_den (C (A 0) (C (longNoun s.long s.jets pend) (C (A 0) (cacheNoun (wsccs s q.2).cache))))
  rw [monoFol_eq]
  refine nock_of_minkR (lib := libP) (t := []) ?_
  unfold compiledMono at hr
  cases hg : Treap.get s.cache.mono b with
  | some s0 =>
    have hg' : Treap.get (wsccs s q.2).cache.mono b = some s0 := hg
    simp only [hg'] at hr
    refine compiledMono_arm libP (nmN := A 0) (wsccs s q.2).cache (wsccs s q.2).cache s0 q.1 b hctx lib_l2
      lib_drvK (longNoun_code _ _ _) (longNoun_jets _ _ _) (longNoun_calls _ _ _) (fun h0 => ?_) r ?_ (A 0) []
    · rw [hg'] at h0
      cases h0
    · simp only [compiledMonoM, hg']
      exact hr
  | none =>
    have hg' : Treap.get (wsccs s q.2).cache.mono b = none := hg
    simp only [hg'] at hr
    have hr' : (unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache).map
        (fun w => (w.1.1, { w.2 with mono := Treap.put w.2.mono b w.1.1 })) = some r := hr
    obtain ⟨w, hw, hp0⟩ := Option.map_eq_some_iff.mp hr'
    refine compiledMono_arm libP (wsccs s q.2).cache w.2 w.1.1 q.1 b hctx lib_l2 lib_drvK (longNoun_code _ _ _)
      (longNoun_jets _ _ _) (longNoun_calls _ _ _) (fun _ => HT s hW hN hR hF b q hq pend hg w hw) r ?_ (A 0) []
    simp only [compiledMonoM, hg']
    exact congrArg some hp0

/-! ## `BodyLink` at the call, from its open parts -/

/-- **The side conditions of the closing induction at the call of `+compile-scc`**, from the invariant and the
model's arm having returned a straight of `b` at a miss: `sccs.cache` after `+scc-of` is sound, the set is the
class of the head `func` of its members, `func` is a key with that class, and THE ROOT `func` HAS CODE. -/
theorem nary_sides {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP RGN s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q)
    (hg : Treap.get s.cache.nary b = none)
    {u : FinMap Bell (Straight TM) × CacheX}
    (hu : sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache = some u)
    {s0 : Straight TM} (hs0 : Treap.get u.1 b = some s0) {func : Bell} (hh : (tapKeys q.1).head? = some func) :
    SccsOK s.long.code q.2 ∧
      (∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func) ∧
      Treap.get q.2 func = some q.1 ∧ ∃ e, Treap.get s.long.code func = some e := by
  have hJ := hN.inv.inv.inv
  have hg' : Treap.get (wsccs s q.2).cache.nary b = none := hg
  have hscc0 : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b := by
    cases hgs : Treap.get s.cache.sccs b with
    | some sc0 =>
      have e : q = (sc0, s.cache.sccs) := by
        unfold sccArmF at hq
        simp only [hgs, Option.some.injEq] at hq
        exact hq.symm
      subst e
      exact hJ.sccs.cls b sc0 hgs
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hgs hq).1
  have hT0 : SccT s.long.code (sccX sccFuelX s.long s.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc0
  have hinl1 : InlInv s.long s.jets (wsccs s q.2).cache.rest.inl := hJ.inl
  have hbc : ∃ e, Treap.get s.long.code b = some e := by
    obtain ⟨k1, k2⟩ := sccArmX_keys (c := (wsccs s q.2).cache) hinl1 hT0 hu
    rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
    · cases hs1.symm.trans hg'
    · exact hc
  obtain ⟨hS', hcls, -, h4⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
  have hfm : func ∈ tapKeys q.1 := List.mem_of_mem_head? hh
  have hfc : CReach s.long.code b func ∧ CReach s.long.code func b := by
    obtain ⟨v, hv⟩ := (mem_tapKeys q.1 func).mp hfm
    exact (hcls func).mp (by unfold Treap.has; simp [hv])
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func :=
    fun x => ⟨fun hx => ⟨hfc.2.trans ((hcls x).mp hx).1, ((hcls x).mp hx).2.trans hfc.1⟩,
      fun hx => (hcls x).mpr ⟨hfc.1.trans hx.1, hx.2.trans hfc.2⟩⟩
  have hkey : Treap.get q.2 func = some q.1 := by
    cases hgf : Treap.get q.2 func with
    | none => exact absurd hgf (h4 func hfc.1)
    | some sf =>
      have e : sf = q.1 := set_ext (fun y => by rw [hS'.cls func sf hgf y, hscc y])
      rw [e]
  exact ⟨hS', hscc, hkey, creach_code hJ.callsIn hfc.1 hbc⟩

/-- **(OPEN) The parts of `BodyLink` at the call of `+compile-scc` that are not paid**, at the state `s` after
`+scc-of` returned the class `scc` and wrote `sccs`, at the root `func`, under the cache `U` of the closing
induction: the callee links T2 (the gate of `+run`, owner PIL), T4 (`+soft-done`), T5
(`+to-straight`) at the door of `member` of every class that the root reaches; the text `HRS` of the gate of
`+run-shape` at the door of `member` of every such class (`rs`, `ShapeGate.lean`; owner helper k30).  The
fact of the state that every value of `call.cole.jets` is the noun of a ring (`ColeRing` of
`lemmas/Link/State/ColeRing.lean`) is NOT a part: it is the antecedent `ColeRing s.jets.cole` of `NaryBodyL`,
`NaryPartsL`, `NaryPartsAtL` (binder `hR` in the proofs), a theorem of the top's invariant `Top.KPR` (track RING,
`lemmas/Link/State/ColeRingPoke.lean`, `ColeRingGate.lean`).  Likewise "a bell with flags has code" is NOT a part:
it is the antecedent `FlagsIn s.jets.flags s.long.code` of the same texts (binder `hF`), a theorem of `OkX` of the
poke's state (`lemmas/Link/State/FlagsIn.lean`).  The three
member steps of every such class that is not alone (`ManySteps`) are THEOREMS since run eight: the `%may` step
and the step of the roll of a sweep from `rs` (`manyMay_drv`, `ManyParts.lean`; `manySw_drv`, `ManySw.lean`), the
step of the roll of `final &` from T2 to T5 and that antecedent (`manyFin_drv`, `ManyFin.lean`, track DRF:
`+coerce-soft` copies the ring of the bell into `%jsf`, the premise `h_ring` of its row).  The same antecedent
pays `SoftRing` of the gen that (T4) is asked at (run nine: `HT4P` takes `SoftRing g`; `bodyLink_drv` and
`manyFin_drv` get `hR`, and the member step supplies it by the walk `SR.runLCS2_softQ`).  The callee link T3
(`+coerce-lazy`) is NOT a part since run nine: `ht3_drv` (`MemT3.lean`) proves `HT3P` at every class and every
state from the row `Gen.CoerceLazy` (the field `t3` is deleted; `naryBodyL_of` calls the theorem). -/
structure NaryParts (s : SX) (scc : FinMap Bell Unit) (sccs : FinMap Bell (FinMap Bell Unit)) (pend : Noun)
    (func : Bell) (U : Drv.Cache) : Prop where
  t2 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code func x → Treap.get sccs x = some sc →
    ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache),
    HT2 (tabX sccFuelX s.long s.jets sccs scc s.cache.rest.inl) (ordX sccFuelX s.long s.jets sccs scc) x
      (FinMap.setNoun sc) (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
      (A 0) (mapN mN) b.toNoun ml run V
  t4 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code func x → Treap.get sccs x = some sc → HT4P (FinMap.setNoun sc)
    (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
  t5 : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code func x → Treap.get sccs x = some sc → HT5P (FinMap.setNoun sc)
    (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
  rs : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code func x → Treap.get sccs x = some sc →
    ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd) (ml top run : Drv.Tbl NeedOrd)
      (V : Drv.Cache),
    HRS (tabX sccFuelX s.long s.jets sccs scc s.cache.rest.inl) (ordX sccFuelX s.long s.jets sccs scc) x
      (FinMap.setNoun sc) (C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long)))
      (A 0) (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun ml top run V

/-- **(OPEN, `+compile-scc`) the parts of `BodyLink` at the call of the gate**, under the hypotheses of
`NaryBodyL`. -/
def NaryPartsL : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    Formalization.SkaModel.Total.ColeRing s.jets.cole →
    Formalization.SkaModel.Total.FlagsIn s.jets.flags s.long.code →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell), (tapKeys q.1).head? = some func →
    Treap.get s.cache.nary b = none →
    ∀ u, sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache = some u →
    ∀ s0 : Straight TM, Treap.get u.1 b = some s0 →
    ∀ U, B1Ctx (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) U func →
      CacheLe [] (cacheOf (wsccs s q.2).cache) U → NaryParts s q.1 q.2 pend func U

/-- **(OPEN) The parts at ANY root that has code and is a key of its class** (run eight, for the trap of
`+compile-unary`, track MONO, whose root is not the head of the class and has no miss of `nary.cache`).  Against
`NaryPartsL` it DROPS three antecedents and one choice: "`func` is the head of the members of the class"
(`(tapKeys q.1).head? = some func`), the miss `Treap.get s.cache.nary b = none`, the return of the model's arm
`sccArmX .. = some u`, and the straight of `b` in it (`Treap.get u.1 b = some s0`).  In their place it takes what
`nary_sides` makes of them: the set is the class of `func`, `func` is a key of `sccs` with that class, `func` has
code.  The proofs of this track (`bodyLink_drv`, `manyMay_drv`, `manySw_drv`) use only these.  THE OWNERS OF THE
FIELDS MUST NOT USE THE DROPPED ANTECEDENTS: a field proved under `NaryPartsL` only does not pay this statement.
Not refuted and not proved: it is a statement of the working cut, not of the top. -/
def NaryPartsAtL : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    Formalization.SkaModel.Total.ColeRing s.jets.cole →
    Formalization.SkaModel.Total.FlagsIn s.jets.flags s.long.code →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell),
    (∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func) →
    Treap.get q.2 func = some q.1 → (∃ e, Treap.get s.long.code func = some e) →
    ∀ U, B1Ctx (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) U func →
      CacheLe [] (cacheOf (wsccs s q.2).cache) U → NaryParts s q.1 q.2 pend func U

/-- The parts at the call of `+compile-scc` are the parts at a root with code (`nary_sides`). -/
theorem naryPartsL_of_at (H : NaryPartsAtL) : NaryPartsL := by
  intro s hW hN hR hF b q hq pend func hh hg u hu s0 hs0 U hU hle
  obtain ⟨-, hscc, hkey, hfc⟩ := nary_sides hN hq hg hu hs0 hh
  exact H s hW hN hR hF b q hq pend func hscc hkey hfc U hU hle

/-- **`BodyLink` at the call of `+compile-scc`, from its open parts** (`bodyLink_drv`): the side conditions are
paid from the invariant (`nary_sides`, `InvX.flags`). -/
theorem naryBodyL_of (HP : NaryPartsL) : NaryBodyL := by
  intro s hW hN hR hF b q hq pend func hh hg u hu s0 hs0 U hU hle
  have hJ := hN.inv.inv.inv
  obtain ⟨hS', hscc, hkey, hfc⟩ := nary_sides hN hq hg hu hs0 hh
  have P := HP s hW hN hR hF b q hq pend func hh hg u hu s0 hs0 U hU hle
  rw [Gen.Drv.compile_scc_in_hit_fol]
  exact bodyLink_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hR P.t2
    (fun x sc _ _ => ht3_drv _ _) P.t4 P.t5
    (fun x sc hx hsc hmem hS1 hal => manySteps_of
      (manyMay_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hx hS1 (P.rs x sc hx hsc))
      (manySw_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hx hS1 (P.rs x sc hx hsc))
      (manyFin_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hx hS1 (P.t2 x sc hx hsc)
        (ht3_drv _ _) (P.t4 x sc hx hsc) (P.t5 x sc hx hsc) hR))

/-! ## The top -/

/-- **The top with the links of `+compiled-mono` and `+compiled-nary` put in**: `Ska.Full` from the link of
`+ska-poke` (track ANA), the trap of `+compile-unary` and `BodyLink` at the call (this track, both open), and the
link of `+optimize` under `OptOK` (track FAST's text).  Through `Ring.fullTopC3R'` since 2026-12-24: the two open
hypotheses are asked only at states whose `call.cole.jets` holds nouns of rings. -/
theorem fullTopD (hS : SkaPokeL) (hT : MonoTrapL) (hB : NaryBodyL) (hC : Fast.OptCoreOK) : Ska.Full :=
  Ring.fullTopC3R' hS (monoL hT) (naryL hB) hC

/-- **A corollary of `fullTopD` with `BodyLink` opened into its parts**: `Ska.Full` from the link of `+ska-poke`,
the trap of `+compile-unary`, the open parts of `BodyLink` at the call (`NaryPartsL`), and the link of `+optimize`.
`NaryPartsL` is a working cut of track DRV (refutation file `S/drv/r7/REFUTE-MANYSTEPS.md`, no unchecked item
since run eight; the callee text of `+run-shape` under `ManySteps` is `HRS`, `ShapeGate.lean`).  The top is
`fullTopD`, on `NaryBodyL`. -/
theorem fullTopParts (hS : SkaPokeL) (hT : MonoTrapL) (hP : NaryPartsL) (hC : Fast.OptCoreOK) : Ska.Full :=
  fullTopD hS hT (naryBodyL_of hP) hC

end Formalization.Link

#print axioms Formalization.Link.nary_sides
#print axioms Formalization.Link.naryPartsL_of_at
#print axioms Formalization.Link.naryBodyL_of
#print axioms Formalization.Link.fullTopParts
#print axioms Formalization.Link.naryL
#print axioms Formalization.Link.monoL
#print axioms Formalization.Link.fullTopD
