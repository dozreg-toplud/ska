import proofs.Link.Compile.CompiledLinks
import proofs.Link.Compile.NockInst

/-! # The closing induction at every root that the trap of `+compile-unary` enters

The trap of `+compile-unary` of `b` enters `+compile-scc-in` at the class of `b` (Hoon 4076) and, through
`+callee-compiled` in the walk by subject (4683), at the class of every bell that the walk asks.  Those bells are
direct callees of the CODE nomm of `b`; the n-ary compile of the class of `b` may have inlined them, so they need
not be reached by the asks of that compile (`AskReach` from `b`).  They are reached by calls (`CReach`).

* **`mono_sides`**: the side conditions at the call of `+compile-unary` (the counterpart of `nary_sides`): `sccs.cache`
  after `+scc-of` is sound, the set is the class of `b`, `b` is a key with that class, `b` has code
  (`Total.unaryArmX_keys`).
* `TX`, `OX`, `lsX`, `NSccI`, `NLeafI`: the table, the order, the noun of `long-ska` and the Nock's side of the
  closing induction at the instance (the texts of `CompileSccBodyLink`, named).
* **`bodyOne_parts`**: `BodyOne` at EVERY class that the root reaches by calls, from the open parts `NaryParts` at the
  root (the proof text of `bodyLink_drv`, which states it at the classes reached by asks).
* **`closeAt`**: the closing induction (`closing`) at any root `ρ` that `b` reaches by calls, under `DemInPlanCtx` at
  `ρ`: from a cache with `PB` at `ρ`, the Nock of `+compile-scc-in` of the class of `ρ` returns, and what the model
  reads of its cache is the end of a derivation `Dem`.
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

/-- **The side conditions at the call of `+compile-unary`**, from the invariant and the model's arm having
returned. -/
theorem mono_sides {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : sccArmF (sccFuelX b s.long s.cache.sccs) b s.long s.cache.sccs = some q)
    {w : (Straight TM × FinMap Bell (Straight TM)) × CacheX}
    (hw : unaryArmX sccFuelX (unaFuelX sccFuelX) b q.1 s.long s.jets s.hot (wsccs s q.2).cache = some w) :
    SccsOK s.long.code q.2 ∧
      (∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b) ∧
      Treap.get q.2 b = some q.1 ∧ ∃ e, Treap.get s.long.code b = some e := by
  have hJ := hN.inv.inv.inv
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
  have hbc : ∃ e, Treap.get s.long.code b = some e :=
    (unaryArmX_keys (c := (wsccs s q.2).cache) hinl1 hT0 hw).1
  obtain ⟨hS', hcls, -, h4⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
  have hkey : Treap.get q.2 b = some q.1 := by
    cases hgf : Treap.get q.2 b with
    | none => exact absurd hgf (h4 b (CReach.refl b))
    | some sf =>
      have e : sf = q.1 := set_ext (fun y => by rw [hS'.cls b sf hgf y, hcls y])
      rw [e]
  exact ⟨hS', hcls, hkey, hbc⟩

/-! ## The instance, named -/

/-- The table of the driver at the call. -/
noncomputable abbrev TX (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) : Drv.Tab :=
  tabX sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl

/-- The classes with their orders at the call. -/
noncomputable abbrev OX (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) : Bell → List Bell × List Bell :=
  ordX sccFuelX s.long s.jets q.2 q.1

/-- The classes and the table of shapes at the call. -/
noncomputable abbrev KS (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) : KC :=
  kcX s.long s.jets q.1 (wsccs s q.2).cache

/-- The cache the driver starts from at the call. -/
noncomputable abbrev CX (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) : Drv.Cache :=
  cacheX sccFuelX s.long s.jets q.1 (wsccs s q.2).cache

/-- The noun of `long-ska` at the call. -/
noncomputable abbrev lsX (s : SX) (pend : Noun) : Noun :=
  C (codeNoun s.long.code) (C (jetsNoun s.jets pend) (C (callsNoun s.long) (FinMap.toNoun Frame.heldNoun s.jets.held)))

/-- The Nock of `+compile-scc-in` of a class, at the call (the text of `CompileSccBodyLink`). -/
abbrev NSccI (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (pend : Noun) :
    KX (KS s q) → Bell → KX (KS s q) → Prop :=
  NSccX (StepQ (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1)) libP
    (Gen.CompileScc.store.env Gen.CompileScc.«s6/compile-scc-in/$».row.f) (lsX s pend) (A 0) compileSccContext (KS s q)

/-- The Nock of `+callee-compiled` at a callee, at the call (the text of `CompileSccBodyLink`). -/
abbrev NLeafI (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (pend : Noun) :
    KX (KS s q) → Bell → NeedOrd → KX (KS s q) → Prop :=
  NLeafX (StepQ (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1)) libP
    (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f) (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context)
    (callsNoun s.long) compileSccContext (lsX s pend) (A 0) (KS s q)

/-- **`BodyOne` at every class that the root reaches by calls, from the open parts `NaryParts` at the root.** -/
theorem bodyOne_parts {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} {pend : Noun} {U : Drv.Cache}
    (hS' : SccsOK s.long.code q.2)
    (hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b)
    (hkey : Treap.get q.2 b = some q.1) (hfc : ∃ e, Treap.get s.long.code b = some e)
    (P : NaryParts s q.1 q.2 (KS s q).rets pend b U)
    (hrets : ∀ (x : Bell) (sc : FinMap Bell Unit), CReach s.long.code b x → Treap.get q.2 x = some sc →
      RetsSccIs (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1) q.2 compileSccContext (lsX s pend) (A 0) sc) {x : Bell}
    (hcx : CReach s.long.code b x) :
    BodyOne (coX (KS s q)) (TX s q) (OX s q) (CX s q) U x (InlJ (TX s q) (OX s q) (KS s q))
      (NSccI s q pend) (NLeafI s q pend) := by
  have hJ := hN.inv.inv.inv
  show BodyOne (coX (KS s q)) (TX s q) (OX s q) (CX s q) U x (InlJ (TX s q) (OX s q) (KS s q))
    (NSccX (StepQ (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1)) libP
      (Gen.CompileScc.store.env Gen.CompileScc.«s6/compile-scc-in/$».row.f) (lsX s pend) (A 0) compileSccContext (KS s q)) (NLeafI s q pend)
  rw [Gen.CompileScc.compile_scc_in_hit_formula]
  obtain ⟨sc, hsc, hS1, hmem⟩ := sccsHitX (j := s.jets) hS' hscc hkey hcx
  by_cases hal : Drv.alone (TX s q) (OX s q x).1 = true
  · exact bodyOne_alone_door hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hsc hmem hS1 hal
      (rTable_call hN hS' hscc) (hrets x sc hcx hsc)
      (fun b cc r h => inlinedText_drv s.long s.jets pend _ b cc r h) (P.runGate x sc hcx hsc) (coerceLazyText_drv _ _)
      (softDoneText_drv _ _) (toStraightText_drv _ _)
  · have hS2 : (OX s q x).2 = (orderM (TX s q) (tapKeys sc)).getD [] := by
      show (orderM (tab0X s.long s.jets) (sccX sccFuelX s.long q.2 q.1 x)).getD [] = _
      rw [show sccX sccFuelX s.long q.2 q.1 x = tapKeys sc from hS1]
      rfl
    exact bodyOne_many_pill (tabX_calls sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) hsc hmem hS1 hS2 hal
      (fun _ h => h) (hrets x sc hcx hsc)
      (manySteps_of
        (manyMay_drv (sccs0 := KS s q) (pend := pend) hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hS1 (rTable_call hN hS' hscc)
          (Shape.hrs_drv _ hJ.scan.invB x sc))
        (manySw_drv (sccs0 := KS s q) (pend := pend) hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hS1 (rTable_call hN hS' hscc)
          (Shape.hrs_drv _ hJ.scan.invB x sc))
        (manyFin_drv (sccs0 := KS s q) (pend := pend) hJ.scan.invB hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hS1 (rTable_call hN hS' hscc) (P.runGate x sc hcx hsc)
          (coerceLazyText_drv _ _) (softDoneText_drv _ _) (toStraightText_drv _ _)))

/-- **The closing induction at a root `ρ` that `b` reaches by calls.** -/
theorem closeAt {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} {pend : Noun} {U : Drv.Cache}
    (hS' : SccsOK s.long.code q.2)
    (hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b)
    (hkey : Treap.get q.2 b = some q.1)
    (hBody : ∀ x, CReach s.long.code b x →
      BodyOne (coX (KS s q)) (TX s q) (OX s q) (CX s q) U x (InlJ (TX s q) (OX s q) (KS s q))
        (NSccI s q pend) (NLeafI s q pend))
    {ρ : Bell} (hρ : CReach s.long.code b ρ)
    (hC : DemInPlanCtx (TX s q) (OX s q) (rkOf s.long.code) (CX s q) U ρ)
    (cN : KX (KS s q)) (hJc : InlJ (TX s q) (OX s q) (KS s q) cN)
    (hpb : PB (TX s q) (OX s q) (CX s q) U ρ (coX (KS s q) cN)) :
    ∃ c', NSccI s q pend cN ρ c' ∧ ∃ D, Dem (TX s q) (OX s q) (coX (KS s q) cN) (OX s q ρ) D ∧ Reads (coX (KS s q) c') D := by
  have hJ := hN.inv.inv.inv
  have hreach : ∀ x, AskReach (TX s q) (OX s q) ρ x → CReach s.long.code b x := fun x hx =>
    hρ.trans (askReachX_creach hJ.scan.invB hJ.cover hJ.callsIn hS' hscc hJ.inl hx)
  exact closing (co := coX (KS s q)) hC
    (hitX (StepQ.refl _ _ _) (inHit_drv libP compileSccContext_din_fits compileSccContext_layer2 (lsX s pend) (A 0))
      (fun x hx => sccsHitX hS' hscc hkey (hreach x hx)))
    (leafHitX (StepQ.refl _ _ _) (ccLink_drv libP))
    (fun k _ => leafMissX (ccLink_drv libP) (soLink_drv libP) compileSccContext_dso_fits compileSccContext_layer2 k)
    (fun x hx => hBody x (hreach x hx)) (rkOf s.long.code ρ + 1) ρ (Nat.lt_succ_self _) (AskReach.refl ρ) cN hJc hpb

end Formalization.Link
