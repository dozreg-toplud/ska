import lemmas.Link.Gate.GateLink
import lemmas.Link.Drv.NaryInst
import lemmas.Link.Drv.MonoInst

/-!
# `+compiled-mono` and `+compiled-nary` at the pill's core, against the poke's model (track DRV, run seven)

Track GATE's top `Link.Gate.fullTopC` takes the links of the two arms as the statements `Gate.MonoL` and
`Gate.NaryL` (`lemmas/Link/Gate/GateLink.lean`): at a state with the invariant, after `+scc-of` of the bell wrote
`sccs.cache`, the Nock of the arm on the core `[corB6 state corLib]` returns the noun of what the model's
`compiledMono` / `compiledNary` returns.  This file ends in

* **`naryL : NaryBodyL → NaryLX`**,
* **`monoL : MonoTrapL → MonoLX`**,

where `MonoLX`, `NaryLX` are the texts of `Gate.MonoL`, `Gate.NaryL` with the side condition `InvXW libP RGN st`
and `InvXN libP RGN st` (track GATE's head `a5a8110ba`; until that head is in the common line the two texts are
written out here, and against GATE's they are `fun h => h`).

THE OPEN HYPOTHESES, one for each arm, both asked under the miss of the cache only and at the state of the call:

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

/-! ## The two targets (the texts of `Gate.MonoL`, `Gate.NaryL` at track GATE's head `a5a8110ba`) -/

/-- The text of `Gate.MonoL` with the side condition `InvXW` and `InvXN`. -/
def MonoLX : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) r, compiledMono AP (wsccs s q.2) b q.1 = some r →
      nock (C monoFol (C (C b.toNoun (FinMap.setNoun q.1)) (C corB6 (C (stNoun (wsccs s q.2) pend) corLib))))
        monoFol = some (C (Straight.toNoun r.1) (cacheNoun r.2))

/-- The text of `Gate.NaryL` with the side condition `InvXW` and `InvXN`. -/
def NaryLX : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) r, compiledNary AP (wsccs s q.2) b q.1 = some r →
      nock (C naryFol (C (C b.toNoun (FinMap.setNoun q.1)) (C corB6 (C (stNoun (wsccs s q.2) pend) corLib))))
        naryFol = some (C (Straight.toNoun r.1) (cacheNoun r.2))

/-! ## The open hypotheses -/

/-- **(OPEN, `+compile-scc`) `BodyLink` at the call of the gate**: at a state with the invariant, after `+scc-of`
of `b` returned the class `q.1` and wrote `q.2`, at a miss of `nary.cache`, where the model's arm `sccArmX`
returned: the Nock of the body of `+compile-scc-in` and of the leaf of a callee follow the closing induction, at
the nouns of the bridge (`code`, `jets`, `calls` of `Frame.longNoun`, the empty `jets-hot`), at the head `func` of
the members of the class. -/
def NaryBodyL : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP RGN s → InvXN (M := FinMap) (H := Unit) libP RGN s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell), (tapKeys q.1).head? = some func →
    Treap.get s.cache.nary b = none →
    ∀ u, sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache = some u →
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
theorem naryL (HB : NaryBodyL) : NaryLX := by
  intro s hW hN b q hq pend r hr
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
      (longNoun_calls _ _ _) (fun _ U hU hle => HB s hW hN b q hq pend func hh hg u hu U hU hle) r ?_ (A 0) []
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
theorem monoL (HT : MonoTrapL) : MonoLX := by
  intro s hW hN b q hq pend r hr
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
      (longNoun_jets _ _ _) (longNoun_calls _ _ _) (fun _ => HT s hW hN b q hq pend hg w hw) r ?_ (A 0) []
    simp only [compiledMonoM, hg']
    exact congrArg some hp0

end Formalization.Link

#print axioms Formalization.Link.naryL
#print axioms Formalization.Link.monoL
