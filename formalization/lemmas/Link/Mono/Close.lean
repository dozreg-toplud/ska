import lemmas.Link.Drv.GateEq
import lemmas.Link.Drv.NockInst

/-! # The closing induction at every root that the trap of `+compile-unary` enters (track MONO, run one)

The trap of `+compile-unary` of `b` enters `+compile-scc-in` at the class of `b` (Hoon 3428) and, through
`+callee-compiled` in the walk by subject (4596), at the class of every bell that the walk asks.  Those bells are
direct callees of the CODE nomm of `b`; the n-ary compile of the class of `b` may have inlined them, so they need
not be reached by the asks of that compile (`AskReach` from `b`).  They are reached by calls (`CReach`).

* **`mono_sides`**: the side conditions at the call of `+compile-unary` (the twin of `nary_sides`): `sccs.cache`
  after `+scc-of` is sound, the set is the class of `b`, `b` is a key with that class, `b` has code
  (`Total.unaryArmX_keys`).
* `TX`, `OX`, `lsX`, `NSccI`, `NLeafI`: the table, the order, the noun of `long-ska` and the Nock's side of the
  closing induction at the instance (the texts of `NaryBodyL`, named).
* **`bodyOne_parts`**: `BodyOne` at EVERY class that the root reaches by calls, from DRV's open parts
  `NaryParts` at the root (the proof text of `bodyLink_drv`, which states it at the classes reached by asks) and
  the fact that every value of `jets.cole` is a ring (`ColeRing`, a hypothesis `hR` here: the `%done` clause is
  DRF's `manyFin_drv`, which reads it).
* **`closeAt`**: the closing induction (`closing`) at any root `ρ` that `b` reaches by calls, under `B1Ctx` at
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

/-- The library of the section is the pill's, in this file only (as in `GateEq.lean`). -/
local instance libAtM : LibAt libP := ⟨⟩

/-- **The side conditions at the call of `+compile-unary`**, from the invariant and the model's arm having
returned. -/
theorem mono_sides {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP RGN s) {b : Bell}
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

/-- The noun of `long-ska` at the call. -/
noncomputable abbrev lsX (s : SX) (pend : Noun) : Noun :=
  C (codeNoun s.jets.flags s.long.code) (C (jetsNoun s.jets pend) (callsNoun s.long))

/-- The Nock of `+compile-scc-in` of a class, at the call (the text of `NaryBodyL`). -/
abbrev NSccI (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (pend : Noun) :
    KX q.2 → Bell → KX q.2 → Prop :=
  NSccX (StepQ (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1)) libP
    (Gen.Drv.st.env Gen.Drv.«s6/compile-scc-in/$».row.f) (lsX s pend) (A 0) drvK q.2

/-- The Nock of `+callee-compiled` at a callee, at the call (the text of `NaryBodyL`). -/
abbrev NLeafI (s : SX) (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (pend : Noun) :
    KX q.2 → Bell → NeedOrd → KX q.2 → Prop :=
  NLeafX (StepQ (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1)) libP
    (Gen.Drv.st.env Gen.Drv.«s6/comp/$/callee-compiled/$».row.f) (den Gen.Drv.st Gen.Drv.callee_compiled_ctxK)
    (callsNoun s.long) drvK (lsX s pend) (A 0) q.2

/-- **`BodyOne` at every class that the root reaches by calls, from DRV's open parts at the root.** -/
theorem bodyOne_parts {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP RGN s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} {pend : Noun} {U : Drv.Cache}
    (hS' : SccsOK s.long.code q.2)
    (hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b)
    (hkey : Treap.get q.2 b = some q.1) (hfc : ∃ e, Treap.get s.long.code b = some e)
    (P : NaryParts s q.1 q.2 pend b U) (hR : Formalization.SkaModel.Total.ColeRing s.jets.cole) {x : Bell}
    (hcx : CReach s.long.code b x) :
    BodyOne (coX q.2) (TX s q) (OX s q) (cacheOf (wsccs s q.2).cache) U x (InlJ (TX s q) q.2)
      (NSccI s q pend) (NLeafI s q pend) := by
  have hJ := hN.inv.inv.inv
  show BodyOne (coX q.2) (TX s q) (OX s q) (cacheOf (wsccs s q.2).cache) U x (InlJ (TX s q) q.2)
    (NSccX (StepQ (TX s q) (OX s q) ((Treap.tap s.long.code).length + 1)) libP
      (Gen.Drv.st.env Gen.Drv.«s6/compile-scc-in/$».row.f) (lsX s pend) (A 0) drvK q.2) (NLeafI s q pend)
  rw [Gen.Drv.compile_scc_in_hit_fol]
  obtain ⟨sc, hsc, hS1, hmem⟩ := sccsHitX (j := s.jets) hS' hscc hkey hcx
  by_cases hal : Drv.alone (TX s q) (OX s q x).1 = true
  · exact bodyOne_alone_door hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hsc hmem hS1 hal
      hR
      (fun b cc r h => t1_drv s.long s.jets pend _ b cc r h) (P.t2 x sc hcx hsc) (ht3_drv _ _)
      (P.t4 x sc hcx hsc) (P.t5 x sc hcx hsc)
  · have hS2 : (OX s q x).2 = (orderM (TX s q) (tapKeys sc)).getD [] := by
      show (orderM (tab0X s.long s.jets) (sccX sccFuelX s.long q.2 q.1 x)).getD [] = _
      rw [show sccX sccFuelX s.long q.2 q.1 x = tapKeys sc from hS1]
      rfl
    exact bodyOne_many_pill (tabX_calls sccFuelX s.long s.jets q.2 q.1 s.cache.rest.inl) hsc hmem hS1 hS2 hal
      (manySteps_of
        (manyMay_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hS1
          (Shape.hrs_drv hJ.scan.invB hJ.flags x sc))
        (manySw_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hS1
          (Shape.hrs_drv hJ.scan.invB hJ.flags x sc))
        (manyFin_drv hJ.scan.invB hJ.flags hfc hJ.cover hJ.callsIn hS' hscc hJ.inl hkey hcx hS1 (P.t2 x sc hcx hsc)
          (ht3_drv _ _) (P.t4 x sc hcx hsc) (P.t5 x sc hcx hsc) hR))

/-- **The closing induction at a root `ρ` that `b` reaches by calls.** -/
theorem closeAt {s : SX} (hN : InvXN (M := FinMap) (H := Unit) libP RGN s) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} {pend : Noun} {U : Drv.Cache}
    (hS' : SccsOK s.long.code q.2)
    (hscc : ∀ x, Treap.has q.1 x = true ↔ CReach s.long.code b x ∧ CReach s.long.code x b)
    (hkey : Treap.get q.2 b = some q.1)
    (hBody : ∀ x, CReach s.long.code b x →
      BodyOne (coX q.2) (TX s q) (OX s q) (cacheOf (wsccs s q.2).cache) U x (InlJ (TX s q) q.2)
        (NSccI s q pend) (NLeafI s q pend))
    {ρ : Bell} (hρ : CReach s.long.code b ρ)
    (hC : B1Ctx (TX s q) (OX s q) (rkOf s.long.code) (cacheOf (wsccs s q.2).cache) U ρ)
    (cN : KX q.2) (hJc : InlJ (TX s q) q.2 cN)
    (hpb : PB (TX s q) (OX s q) (cacheOf (wsccs s q.2).cache) U ρ (coX q.2 cN)) :
    ∃ c', NSccI s q pend cN ρ c' ∧ ∃ D, Dem (TX s q) (OX s q) (coX q.2 cN) (OX s q ρ) D ∧ Reads (coX q.2 c') D := by
  have hJ := hN.inv.inv.inv
  have hreach : ∀ x, AskReach (TX s q) (OX s q) ρ x → CReach s.long.code b x := fun x hx =>
    hρ.trans (askReachX_creach hJ.scan.invB hJ.cover hJ.callsIn hS' hscc hJ.inl hx)
  exact closing (co := coX q.2) hC
    (hitX (StepQ.refl _ _ _) (inHit_drv libP drvK_din_den drvK_l2 (lsX s pend) (A 0))
      (fun x hx => sccsHitX hS' hscc hkey (hreach x hx)))
    (leafHitX (StepQ.refl _ _ _) (ccLink_drv libP))
    (fun k _ => leafMissX (ccLink_drv libP) (soLink_drv libP) drvK_dso_den drvK_l2 k)
    (fun x hx => hBody x (hreach x hx)) (rkOf s.long.code ρ + 1) ρ (Nat.lt_succ_self _) (AskReach.refl ρ) cN hJc hpb

end Formalization.Link

#print axioms Formalization.Link.mono_sides
#print axioms Formalization.Link.bodyOne_parts
#print axioms Formalization.Link.closeAt
