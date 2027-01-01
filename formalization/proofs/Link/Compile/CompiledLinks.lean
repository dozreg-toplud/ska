import proofs.Link.Poke.GateLink
import proofs.Link.Compile.NaryInst
import proofs.Link.Compile.MonoInst
import proofs.Link.Compile.BodyPill
import proofs.Link.RunShape.RunShapeDrv
import proofs.Link.Compile.MemCoerceLazy
import proofs.Link.Compile.MemToStraight
import proofs.Link.Compile.MemSoftDone
import proofs.Link.Compile.ManyParts
import proofs.Link.Compile.ManySw
import proofs.Link.Compile.ManyFin
import proofs.Link.State.PokeLink
import proofs.Link.Compile.RetsSccLinkProved

/-!
# The links of `+compiled-mono` and `+compiled-nary`, each from a statement about the arm it calls

The link of `+poke` (`pokeLink_of_callee_links`, `proofs/Link/State/PokeLink.lean`) takes the links of the
two arms as the statements `CompiledMonoLink` and `CompiledNaryLink`: at a state with the invariant,
after `+scc-of` of the bell wrote `sccs.cache`, the Nock of the arm on the core `[corB6 state corLib]` returns the
noun of what the model's `compiledMono` / `compiledNary` returns.

This file reduces each of the two links to a statement about the arm that it calls.  Those statements are
theorems of `proofs/Link/Mono`, and `proofs/Link/Mono/CompiledLinksProved.lean` puts the pieces together.

* **`compiledNaryLink_of_body : CompileSccBodyLink → CompiledNaryLink`**.  `CompileSccBodyLink` is `BodyLink` of
  the closing induction of `+compile-scc` (the Nock of the body of `+compile-scc-in` and of the leaf of a callee,
  `proofs/Link/Compile/BodyInv.lean`), at the class that `+scc-of` returned, where the model's arm `sccArmX`
  returned.
* **`compiledMonoLink_of_trap : CompileUnaryTrapLink → CompiledMonoLink`**.  `CompileUnaryTrapLink` says that
  the trap of `+compile-unary` returns the noun of the product of the model's arm `unaryArmX`.  It is proved by
  `compileUnaryTrapLink_of_run_links` (`proofs/Link/Mono/Cut.lean`).
* **`compileSccBodyLink_of_parts_at_head : CompileSccPartsLinkAtHead → CompileSccBodyLink`**: `BodyLink` at
  the call from its part `NaryParts` (the callee link T2 of `member`, which is the link of the gate of `+run`), by
  `bodyLink_drv`.  The three member steps of a class that is not alone are `manyMay_drv`, `manySw_drv`
  (`ManySw.lean`) and `manyFin_drv` (`ManyFin.lean`).  Proved on the way: T1 (`inlinedText_drv`), the leaf, `ClassLaws` on
  the pill, the Nock's steps between the member steps, the body of a class alone up to T2 to T5 and "the root has code"
  (`nary_sides`: the model's arm returned a straight of `b`
  at a miss).
* **`compileSccPartsLinkAtHead_of_member : CompileSccPartsLinkAtMember → CompileSccPartsLinkAtHead`**.
  `CompileSccPartsLinkAtMember` is the same statement at any root that has code and is a key of its class.  It is
  the theorem `compileSccPartsLinkAtMember` of `proofs/Link/Mono/RunParts.lean`.

The statements about the arms are asked under the miss of the cache only and at the state of the call.

ALSO PROVED HERE, none of it left as a hypothesis:

* the context: the core `[corB6 state corLib]` fits what the bells of the two gates know of their context
  (`nary_ctx_fits`, `mono_ctx_fits`), the library and the driver's core under `corLib` (`Gate.lib_layer2`,
  `Gate.lib_compileSccContext`), `code`, `jets`, `calls` of `long-ska` (`longNoun_code`, `longNoun_jets`, `longNoun_calls`);
* the formulas: `Gate.naryFol`, `Gate.monoFol` are the formulas of the rows of table `CompileScc` (kernel);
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

/-! ## The statements about the two arms -/

/-- **(`+compile-scc`) `BodyLink` at the call of the gate**: at a state with the invariant, after `+scc-of`
of `b` returned the class `q.1` and wrote `q.2`, at a miss of `nary.cache`, where the model's arm `sccArmX`
returned a straight of `b`: the Nock of the body of `+compile-scc-in` and of the leaf of a callee follow the closing induction, at
the nouns of the bridge (`code`, `jets`, `calls` of `Frame.longNoun`, the empty `jets-hot`), at the head `func` of
the members of the class. -/
def CompileSccBodyLink : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP s → InvXN (M := FinMap) (H := Unit) libP s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell), (tapKeys q.1).head? = some func →
    Treap.get s.cache.nary b = none →
    ∀ u, sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache = some u →
    ∀ s0 : Straight TM, Treap.get u.1 b = some s0 →
    ∀ U, DemInPlanCtx (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        (rkOf s.long.code) (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U func →
      CacheLe [] (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U →
      BodyLink (coX (kcX s.long s.jets q.1 (wsccs s q.2).cache)) (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
        (ordX sccFuelX s.long s.jets q.2 q.1) (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U func
        (InlJ (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
          (kcX s.long s.jets q.1 (wsccs s q.2).cache))
        (NSccX (StepQ (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
            (ordX sccFuelX s.long s.jets q.2 q.1) ((Treap.tap s.long.code).length + 1)) libP
          (Gen.CompileScc.store.env Gen.CompileScc.«s6/compile-scc-in/$».row.f)
          (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held)))) (A 0) compileSccContext (kcX s.long s.jets q.1 (wsccs s q.2).cache))
        (NLeafX (StepQ (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl)
            (ordX sccFuelX s.long s.jets q.2 q.1) ((Treap.tap s.long.code).length + 1)) libP
          (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f)
          (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) (callsNoun s.long) compileSccContext
          (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held)))) (A 0) (kcX s.long s.jets q.1 (wsccs s q.2).cache))

/-- **(`+compile-unary`) the trap of `+compile-unary` at the call of the gate**: at a state with the
invariant, after `+scc-of` of `b`, at a miss of `mono.cache`, where the model's arm `unaryArmX` returned
`[[s n] cT]`: the trap, on the sample `[b scc [code jets calls] jets-hot cache]` of the bridge, returns the noun
of that product. -/
def CompileUnaryTrapLink : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP s → InvXN (M := FinMap) (H := Unit) libP s → NaryRets s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun), Treap.get s.cache.mono b = none →
    ∀ w, unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache = some w →
      minkR libP (A 0) [] (C cuTrapBat
        (C (C b.toNoun (C (FinMap.setNoun q.1)
            (C (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held))))
              (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
          (C (cuFolOf cuTrapBat)
            (C (C b.toNoun (C (FinMap.setNoun q.1)
                (C (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held))))
                  (C (A 0) (cacheNoun (wsccs s q.2).cache)))))
              compileSccContext)))) cuTrapBat =
        some (Tone.zero (C (C (Straight.toNoun w.1.1) (FinMap.toNoun Straight.toNoun w.1.2)) (cacheNoun w.2)))

/-! ## The context of the two gates -/

theorem naryFol_eq : naryFol = Gen.CompileScc.store.env Gen.CompileScc.«s3/compiled-nary/$».row.f := by
  rw [Gen.CompileScc.compiled_nary_formula]
  unfold naryFol plainBody naryA
  kernel_rfl

theorem monoFol_eq : monoFol = Gen.CompileScc.store.env Gen.CompileScc.«s3/compiled-mono/$».row.f := by
  rw [Gen.CompileScc.compiled_mono_formula]
  unfold monoFol plainBody monoA
  kernel_rfl

theorem nary_ctxK_eq : Gen.CompileScc.compiled_nary_context = Gen.CompileScc.k374 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- The core `[corB6 state corLib]` fits what the bell of `+compiled-nary` knows of the context of its gate, for
every noun in the place of the state. -/
theorem nary_ctx_fits (sn : Noun) : fits Gen.CompileScc.store Gen.CompileScc.compiled_nary_context (C corB6 (C sn corLib)) := by
  rw [nary_ctxK_eq]
  refine fits_cellI ?_ (fits_cellI trivial ?_)
  · prove_fits_constant
  · prove_fits_constant

theorem longNoun_code (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 14 (longNoun L j pend) = some (codeNoun L.code) := by
  simp [longNoun, nock_exec]

theorem longNoun_jets (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 2 (longNoun L j pend) = some (jetsNoun j pend) := by
  simp [longNoun, nock_exec]

theorem longNoun_held (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 126 (longNoun L j pend) = some (FinMap.toNoun Frame.heldNoun j.held) := by
  simp [longNoun, nock_exec]

/-! ## `+compiled-nary` -/

/-- **(G6) THE LINK OF `+compiled-nary`**, under `BodyLink` of the closing induction at the call. -/
theorem compiledNaryLink_of_body (HB : CompileSccBodyLink) : CompiledNaryLink := by
  unfold CompiledNaryLink
  intro s hW hN b q hq pend r hr
  have hJ := hN.inv.inv.inv
  have hctx := nary_ctx_fits (C (A 0) (C (longNoun s.long s.jets pend) (C (A 0) (cacheNoun (wsccs s q.2).cache))))
  rw [naryFol_eq]
  refine nock_of_minkR (lib := libP) (t := []) ?_
  unfold compiledNary at hr
  cases hg : Treap.get s.cache.nary b with
  | some s0 =>
    have hg' : Treap.get (wsccs s q.2).cache.nary b = some s0 := hg
    simp only [hg'] at hr
    refine compiledNary_drv libP (wsccs s q.2).cache (wsccs s q.2).cache
      (Treap.empty : FinMap Bell (Straight TM)) q.1 b hctx lib_layer2 lib_compileSccContext (longNoun_code _ _ _)
      (longNoun_jets _ _ _) (longNoun_calls _ _ _) (longNoun_held _ _ _) (fun h0 => ?_) r ?_ (A 0) []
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
      hinl1 hJ.rets hW.whole hW.dom hh hkey hctx lib_layer2 lib_compileSccContext (longNoun_code _ _ _) (longNoun_jets _ _ _)
      (longNoun_calls _ _ _) (longNoun_held _ _ _) (fun _ U hU hle => HB s hW hN b q hq pend func hh hg u hu s0 hs0 U hU hle) r ?_ (A 0) []
    simp only [hg']
    exact hr'

/-! ## `+compiled-mono` -/

theorem mono_ctxK_eq : Gen.CompileScc.compiled_mono_context = Gen.CompileScc.k477 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- The core `[corB6 state corLib]` fits what the bell of `+compiled-mono` knows of the context of its gate. -/
theorem mono_ctx_fits (sn : Noun) : fits Gen.CompileScc.store Gen.CompileScc.compiled_mono_context (C corB6 (C sn corLib)) := by
  rw [mono_ctxK_eq]
  refine fits_cellI ?_ (fits_cellI trivial ?_)
  · prove_fits_constant
  · prove_fits_constant

/-- **(G5) THE LINK OF `+compiled-mono`**, under the trap of `+compile-unary` at the call. -/
theorem compiledMonoLink_of_trap (HT : CompileUnaryTrapLink) : CompiledMonoLink := by
  unfold CompiledMonoLink
  intro s hW hN hR b q hq pend r hr
  have hctx := mono_ctx_fits (C (A 0) (C (longNoun s.long s.jets pend) (C (A 0) (cacheNoun (wsccs s q.2).cache))))
  rw [monoFol_eq]
  refine nock_of_minkR (lib := libP) (t := []) ?_
  unfold compiledMono at hr
  cases hg : Treap.get s.cache.mono b with
  | some s0 =>
    have hg' : Treap.get (wsccs s q.2).cache.mono b = some s0 := hg
    simp only [hg'] at hr
    refine compiledMono_arm libP (nmN := A 0) (wsccs s q.2).cache (wsccs s q.2).cache s0 q.1 b hctx lib_layer2
      lib_compileSccContext (longNoun_code _ _ _) (longNoun_jets _ _ _) (longNoun_calls _ _ _) (longNoun_held _ _ _) (fun h0 => ?_) r ?_ (A 0) []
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
    refine compiledMono_arm libP (wsccs s q.2).cache w.2 w.1.1 q.1 b hctx lib_layer2 lib_compileSccContext (longNoun_code _ _ _)
      (longNoun_jets _ _ _) (longNoun_calls _ _ _) (longNoun_held _ _ _) (fun _ => HT s hW hN hR b q hq pend hg w hw) r ?_ (A 0) []
    simp only [compiledMonoM, hg']
    exact congrArg some hp0

/-! ## `BodyLink` at the call, from its open parts -/

/-- **The side conditions of the closing induction at the call of `+compile-scc`**, from the invariant and the
model's arm having returned a straight of `b` at a miss: `sccs.cache` after `+scc-of` is sound, the set is the
class of the head `func` of its members, `func` is a key with that class, and THE ROOT `func` HAS CODE. -/
theorem nary_sides {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP s) {b : Bell}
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

/-- **The part of `BodyLink` at the call of `+compile-scc` that the closing induction takes as given**, at the state
`s` after `+scc-of` returned the class `scc` and wrote `sccs`, at the root `func`, under the cache `U` of the closing
induction and the table `R` of shapes the driver compiles with: the callee link T2 (the gate of `+run`) at the door of `member` of every class that the root reaches (one
field).  The callee link T4 (`+soft-done`) is NOT a part: `softDoneText_drv` (`MemSoftDone.lean`) proves `SoftDoneText` at every class, every
gen of the mode `%run`, from the gates of the tables `Gen.SoftDone` and `Gen.SoftEmit` (the field `t4` is
deleted; `compileSccBodyLink_of_parts_at_head` and `bodyOne_parts` of `proofs/Link/Mono/Close.lean` call the theorem).
The text `HRS` of the gate of `+run-shape` there is a THEOREM (`Shape.hrs_drv`,
`proofs/Link/RunShape/RunShapeDrv.lean`).  The three member
steps of every such class that is not alone (`ManySteps`) are THEOREMS: the `%may` step and the step of the roll of a
sweep from `Shape.hrs_drv` (`manyMay_drv`, `ManyParts.lean`; `manySw_drv`, `ManySw.lean`), the step of the roll of
`final &` from T2 to T5 (`manyFin_drv`, `ManyFin.lean`).  The callee link T3 (`+coerce-lazy`) is NOT a part: `coerceLazyText_drv` (`MemCoerceLazy.lean`) proves `CoerceLazyText` at
every class and every state from the row `Gen.CoerceLazy`.  The callee link T5 (`+to-straight`) is NOT a part:
`toStraightText_drv` (`MemToStraight.lean`) proves `ToStraightText` at every class and every gen of the mode `%run` from the gate of the table
`Gen.ToStraight` (the field `t5` is deleted; `compileSccBodyLink_of_parts_at_head`, `bodyOne_parts` of
`proofs/Link/Mono/Close.lean` and `monoTrap_at` of `proofs/Link/Mono/Cut.lean` call the theorem). -/
structure NaryParts (s : SX) (scc : FinMap Bell Unit) (sccs : FinMap Bell (FinMap Bell Unit)) (R : RTbl)
    (pend : Noun) (func : Bell) (U : Drv.Cache) : Prop where
  runGate : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code func x → Treap.get sccs x = some sc →
    ∀ (b : Bell) (mN : FinMap Bell (Straight TM)) (ml run : Drv.Tbl NeedOrd) (V : Drv.Cache),
    RunGateText (tabX sccFuelX s.long s.jets sccs scc s.cache.rest.inl) (ordX sccFuelX s.long s.jets sccs scc) R x
      (FinMap.setNoun sc) (C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held))))
      (A 0) (mapN mN) b.toNoun ml run V

/-- **(`+compile-scc`) the part of `BodyLink` at the call of the gate**, under the hypotheses of
`CompileSccBodyLink`. -/
def CompileSccPartsLinkAtHead : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP s → InvXN (M := FinMap) (H := Unit) libP s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell), (tapKeys q.1).head? = some func →
    Treap.get s.cache.nary b = none →
    ∀ u, sccArmX sccFuelX (sccCFuelX sccFuelX) q.1 s.long s.jets s.hot (wsccs s q.2).cache = some u →
    ∀ s0 : Straight TM, Treap.get u.1 b = some s0 →
    ∀ U, DemInPlanCtx (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        (rkOf s.long.code) (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U func →
      CacheLe [] (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U → NaryParts s q.1 q.2 (kcX s.long s.jets q.1 (wsccs s q.2).cache).rets pend func U

/-- **The part at ANY root that has code and is a key of its class** (for the trap of
`+compile-unary`, whose root is not the head of the class and has no miss of `nary.cache`).  Against
`CompileSccPartsLinkAtHead` it DROPS three antecedents and one choice: "`func` is the head of the members of the class"
(`(tapKeys q.1).head? = some func`), the miss `Treap.get s.cache.nary b = none`, the return of the model's arm
`sccArmX .. = some u`, and the straight of `b` in it (`Treap.get u.1 b = some s0`).  In their place it takes what
`nary_sides` makes of them: the set is the class of `func`, `func` is a key of `sccs` with that class, `func` has
code.  The proofs of this directory (`bodyLink_drv`, `manyMay_drv`, `manySw_drv`) use only these.  A proof of the
field must not use the dropped antecedents: a field proved under `CompileSccPartsLinkAtHead` only does not give this
statement.  It is a theorem: `compileSccPartsLinkAtMember` of `proofs/Link/Mono/RunParts.lean`. -/
def CompileSccPartsLinkAtMember : Prop :=
  ∀ (s : SX), InvXW (M := FinMap) (H := Unit) libP s → InvXN (M := FinMap) (H := Unit) libP s →
    ∀ (b : Bell) q, sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q →
    ∀ (pend : Noun) (func : Bell),
    (∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func) →
    Treap.get q.2 func = some q.1 → (∃ e, Treap.get s.long.code func = some e) →
    ∀ U, DemInPlanCtx (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
        (rkOf s.long.code) (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U func →
      CacheLe [] (cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache) U → NaryParts s q.1 q.2 (kcX s.long s.jets q.1 (wsccs s q.2).cache).rets pend func U

/-- The parts at the call of `+compile-scc` are the parts at a root with code (`nary_sides`). -/
theorem compileSccPartsLinkAtHead_of_member (H : CompileSccPartsLinkAtMember) : CompileSccPartsLinkAtHead := by
  intro s hW hN b q hq pend func hh hg u hu s0 hs0 U hU hle
  obtain ⟨-, hscc, hkey, hfc⟩ := nary_sides hN hq hg hu hs0 hh
  exact H s hW hN b q hq pend func hscc hkey hfc U hU hle

/-- **The table of shapes the driver compiles with, at the call**: `RTable` (`RetsKeys.lean`) of `cacheX`'s `rets`. -/
theorem rTable_call {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP s)
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} {func : Bell} (hS' : SccsOK s.long.code q.2)
    (hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code func x ∧ CReach s.long.code x func) :
    RTable (tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) (ordX sccFuelX s.long s.jets q.2 q.1)
      (kcX s.long s.jets q.1 (wsccs s q.2).cache).rets := by
  have hJ := hN.inv.inv.inv
  obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.mp
    (retsX_isSome sccFuelX_ok hJ.scan.invB hJ.cover hJ.callsIn hS' hscc hJ.inl s.cache.rest.rets)
  have e : (kcX s.long s.jets q.1 (wsccs s q.2).cache).rets = rt := cacheX_rets (c := (wsccs s q.2).cache) hrt
  rw [e]
  exact rTable_tabX hJ.scan.invB hJ.cover hJ.callsIn hS' hscc hJ.inl hJ.rets hrt

/-- **`BodyLink` at the call of `+compile-scc`, from its part** (`bodyLink_drv`): the side conditions
come from the invariant (`nary_sides`). -/
theorem compileSccBodyLink_of_parts_at_head (HP : CompileSccPartsLinkAtHead) :
    CompileSccBodyLink := by
  intro s hW hN b q hq pend func hh hg u hu s0 hs0 U hU hle
  have hJ := hN.inv.inv.inv
  obtain ⟨hS', hscc, hkey, hfc⟩ := nary_sides hN hq hg hu hs0 hh
  have P := HP s hW hN b q hq pend func hh hg u hu s0 hs0 U hU hle
  rw [Gen.CompileScc.compile_scc_in_hit_formula]
  exact bodyLink_drv hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey
    (rTable_call hN hS' hscc) (retsSccLink s hN b q hq pend func hscc hkey hfc) P.runGate
    (fun x sc _ _ => coerceLazyText_drv _ _) (fun x sc _ _ => softDoneText_drv _ _) (fun x sc _ _ => toStraightText_drv _ _)
    (fun x sc hx hsc hmem hS1 hal => manySteps_of
      (manyMay_drv hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hx hS1
        (rTable_call hN hS' hscc) (Shape.hrs_drv _ hJ.scan.invB x sc))
      (manySw_drv hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hx hS1
        (rTable_call hN hS' hscc) (Shape.hrs_drv _ hJ.scan.invB x sc))
      (manyFin_drv hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hx hS1
        (rTable_call hN hS' hscc) (P.runGate x sc hx hsc)
        (coerceLazyText_drv _ _) (softDoneText_drv _ _) (toStraightText_drv _ _)))

end Formalization.Link
