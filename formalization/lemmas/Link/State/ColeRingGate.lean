import lemmas.Link.Gate.GateTop
import lemmas.Link.Fast.OptL
import lemmas.Link.State.ColeRingPoke
import lemmas.Link.State.FlagsIn

/-!
# The gate of `+poke` and the top with the ring clause (track RING, run one, 2026-12-24)

`Gate.MonoL` and `Gate.NaryL` (`lemmas/Link/Gate/GateLink.lean`) ask the links of `+compiled-mono` and
`+compiled-nary` at EVERY state with `InvXW` and `InvXN`.  At a state whose `call.cole` holds a noun that is not a
ring they ask too much: the Nock copies the noun into `%caf` / `%jmf` / `%jsf`, the model writes `ringOfNoun` of it
(track DRF's `S/drf/REFUTE-RING.md`).  "Every value of `call.cole` is a ring" is an invariant of the cores of the
top (`Top.KPR`, `ColeRingPoke.lean`), so the links may assume it.  This file is the line of the gate and of the top
with that one assumption threaded: the same proofs as the older line, each with one more argument.  The older line
is NOT edited and NOT deleted (coordinator's ruling (N), 2026-12-24 04:50); nothing below changes a statement of
it.

WHAT SUPERSEDES WHAT (for the reader who deletes the older line later; `Gate.` is `lemmas/Link/Gate/`, `Fast.` is
`lemmas/Link/Fast/`):

| here (`Formalization.Link.Ring`) | supersedes | the difference |
|---|---|---|
| `MonoLR` | `Gate.MonoL` (`GateLink.lean`) | `→ ColeRing st.jets.cole` after the two invariants |
| `NaryLR` | `Gate.NaryL` (`GateLink.lean`) | the same |
| `step_coreR` | `Gate.step_core` | takes `MonoLR` / `NaryLR` and `ColeRing st.jets.cole` |
| `dire_coreR` | `Gate.dire_core` | the same |
| `full_coreR` | `Gate.full_core` | takes `MonoLR` and `ColeRing` of the `call.cole` the scan leaves |
| `PokeLinkCoreR` | `Gate.PokeLinkCore` | one more premise, `RingInv s` |
| `pokeLinkCoreR_of` | `Gate.pokeLinkCore_of` | past the scan the ring clause is `Total.scanArmX_ring` |
| `link_in_dom_coreR` | `Gate.link_in_dom_core` (`GateTop.lean`) | takes `RingInv st` |
| `hpm_of_links_coreR` | `Gate.hpm_of_links_core` | `PokeModelAt` at the invariant `Top.KPR`, not at `invTop` |
| `fullTopGR` | `Gate.fullTopG` | the invariant of the top is `Top.KPR` (`kpr_start`, `direG_PR`) for `Top.KP` |
| `fullTopCR` | `Gate.fullTopC` | on `MonoLR`, `NaryLR` |
| `fullTopC3R'` | `Fast.fullTopC3'` (`OptL.lean`) | on `MonoLR`, `NaryLR` |

`Gate.SkaPokeL`, `Gate.OptL`, `Gate.FastL`, `Fast.OptCoreOK` are used as they are: they need no ring.
`monoLR_of_monoL`, `naryLR_of_naryL`, `pokeLinkCoreR_of_core`: each new text follows from the older one (the new
texts are WEAKER), so `fullTopGR` is a narrowing of `Gate.fullTopG`.

Read by `lemmas/Link/Drv/GateEq.lean`: `MonoTrapL` and `NaryBodyL` take the same assumption, `monoL` / `naryL`
conclude `MonoLR` / `NaryLR`, and `Link.fullTopD` is `fullTopC3R'` with the two put in.

THE SECOND ASSUMPTION (track RING, run two, 2026-12-24): `MonoLR` and `NaryLR` are asked where, besides, A BELL
WITH FLAGS HAS CODE (`Total.FlagsIn st.jets.flags st.long.code`, `lemmas/Link/State/FlagsIn.lean`), right after
`ColeRing st.jets.cole`.  The model keeps the flags of the entries of `code` in a map of their own, and the gate of
`+run` reads the flag from the code table, so the links are false at a state with a flag and no code; the two
invariants `InvXW`, `InvXN` have only "a bell with code has flags".  The clause needs no new invariant of the
cores: it is `OkX.flagsIn`, and `OkX` of the poke's state is already a binder of `PokeLinkCoreR` (paid by
`bridge.dec_ok` in `link_in_dom_coreR`).  `step_coreR`, `dire_coreR`, `full_coreR` take it as one more argument,
and `pokeLinkCoreR_of` supplies it at the two states where the links are asked: at a `%dire` the poke's state
(`hok.flagsInT`), at a `%full` the state behind the scan (`Frame.scanArmX_flagsIn hok hk'`).  The texts of
`PokeLinkCoreR`, `link_in_dom_coreR`, `hpm_of_links_coreR`, `fullTopGR`, `fullTopCR`, `fullTopC3R'` did not change;
`MonoLR`, `NaryLR` got WEAKER.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization.Link.Ring

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link Formalization.SkaModel.Top
open Formalization.Compiler.FastC
open Formalization.Link.Gate

/-- The library of the section is the pill's, in this file only (as in `GateLink.lean`). -/
local instance libAtRG : LibAt libP := ⟨⟩

/-! ## The two links with the ring clause -/

/-- **(G5) THE LINK OF `+compiled-mono`, asked where every value of `call.cole` is a ring and a bell with flags
has code**: `Gate.MonoL` with two more assumptions on the state. -/
def MonoLR : Prop :=
  ∀ (st : SX), InvXW (M := FinMap) (H := Unit) libP RGN st → InvXN (M := FinMap) (H := Unit) libP RGN st →
    ColeRing st.jets.cole → FlagsIn st.jets.flags st.long.code → ∀ (b : Bell) q,
    sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q →
    ∀ (pend : Noun) r, compiledMono AP (wsccs st q.2) b q.1 = some r →
      nock (C monoFol (C (C b.toNoun (FinMap.setNoun q.1)) (C corB6 (C (stNoun (wsccs st q.2) pend) corLib))))
        monoFol = some (C (Straight.toNoun r.1) (cacheNoun r.2))

/-- **(G6) THE LINK OF `+compiled-nary`, asked where every value of `call.cole` is a ring and a bell with flags
has code**: `Gate.NaryL` with two more assumptions on the state. -/
def NaryLR : Prop :=
  ∀ (st : SX), InvXW (M := FinMap) (H := Unit) libP RGN st → InvXN (M := FinMap) (H := Unit) libP RGN st →
    ColeRing st.jets.cole → FlagsIn st.jets.flags st.long.code → ∀ (b : Bell) q,
    sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q →
    ∀ (pend : Noun) r, compiledNary AP (wsccs st q.2) b q.1 = some r →
      nock (C naryFol (C (C b.toNoun (FinMap.setNoun q.1)) (C corB6 (C (stNoun (wsccs st q.2) pend) corLib))))
        naryFol = some (C (Straight.toNoun r.1) (cacheNoun r.2))

/-- The older text gives the new one. -/
theorem monoLR_of_monoL (h : MonoL) : MonoLR := fun st hW hN _ _ => h st hW hN

/-- The older text gives the new one. -/
theorem naryLR_of_naryL (h : NaryL) : NaryLR := fun st hW hN _ _ => h st hW hN

/-! ## The compile step, `%dire`, `%full` at the pill's core -/

attribute [local irreducible] corB2 corB6 corLib optK drvK ana layer2 monoA naryA sccA optA skaA gateDireF gateFullF
  gateJetTest

/-- **The three callees of the compile step** where the model's step returns (`Gate.step_core` with the ring
clause). -/
theorem step_coreR (m : Bool) (hC : bif m then MonoLR else NaryLR) (hO : OptL) {st : SX}
    (hW : InvXW (M := FinMap) (H := Unit) libP RGN st) (hI : InvXN (M := FinMap) (H := Unit) libP RGN st)
    (hR : ColeRing st.jets.cole) (hF : FlagsIn st.jets.flags st.long.code) {b : Bell} {p : Straight TM × SX}
    (h : compileStepF AP (optArm passesH) st b m = some p) (pend : Noun) :
    ∃ (q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (r : Straight TM × PokeM.Cache FinMap TM (CRX FinMap)),
      p.2 = { wsccs st q.2 with cache := r.2 } ∧
      nock (C sccFol (C (C b.toNoun (C (callsNoun st.long) (FinMap.toNoun FinMap.setNoun st.cache.sccs))) drvK))
        sccFol = some (C (FinMap.setNoun q.1) (FinMap.toNoun FinMap.setNoun q.2)) ∧
      nock (C (bif m then monoFol else naryFol) (C (C b.toNoun (FinMap.setNoun q.1))
          (C corB6 (C (stNoun (wsccs st q.2) pend) corLib)))) (bif m then monoFol else naryFol) =
        some (C (Straight.toNoun r.1) (cacheNoun r.2)) ∧
      nock (C optFol (C (Straight.toNoun r.1) optK)) optFol = some (Straight.toNoun p.1) := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨out, ho, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  refine ⟨q, r, rfl, sccOf_core hI.inv.inv.inv.callsIn hq', ?_, hO st hW hI b q hq' m r hr out ho⟩
  cases m with
  | true => exact hC st hW hI hR hF b q hq' pend r hr
  | false => exact hC st hW hI hR hF b q hq' pend r hr

/-- **THE `%dire` BRANCH AT THE PILL'S CORE** (`Gate.dire_core` with the ring clause). -/
theorem dire_coreR (hM : MonoLR) (hN : NaryLR) (hO : OptL) {s : SX}
    (hW : InvXW (M := FinMap) (H := Unit) libP RGN s) (hI : InvXN (M := FinMap) (H := Unit) libP RGN s)
    (hR : ColeRing s.jets.cole) (hF : FlagsIn s.jets.flags s.long.code) (b : Bell) (m : Bool)
    {p : Straight TM × SX}
    (h : compileStepF AP (optArm passesH) s b m = some p) (pend gb ovo : Noun) :
    nock (C (Ovum.toNoun (Ovum.dire b m)) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateDireF =
      some (C (Prod.toNoun (Prod.ir b p.1 (A 0))) (coreNoun corB2 corB6 corLib p.2 pend)) := by
  obtain ⟨q, r, e, h1, h2, h3⟩ := step_coreR m (by cases m <;> assumption) hO hW hI hR hF h pend
  rw [e]
  have hrun := gateDire_run lib_drvK lib_optK gb ovo corB2 corB6 b.toNoun m (jetsNoun s.jets pend) (memoNoun s.long.memo)
    (codeNoun s.jets.flags s.long.code) (callsNoun s.long)
    (C (FinMap.toNoun FinMap.setNoun s.long.vars) (FinMap.toNoun (fun (e : VarEntry FinMap) => e.seek.toNoun) s.long.code)) (A 0)
    (FinMap.toNoun Straight.toNoun s.cache.nary) (FinMap.toNoun Straight.toNoun s.cache.mono)
    (FinMap.toNoun FinMap.setNoun s.cache.sccs) (FinMap.toNoun Nomm.toNoun s.cache.rest.inl)
    (FinMap.toNoun NeedOrd.toNoun s.cache.rest.sure)
    drvK_scc (fastArm_nock scc_fast drvK) h1 mono_at (fun x => plainArm_nock mono_plain _)
    nary_at (fun x => plainArm_nock nary_plain _) h2 optK_opt (fastArm_nock opt_fast optK) h3
  exact hrun

/-- **THE `%full` BRANCH AT THE PILL'S CORE**, past the scan (`Gate.full_core` with the ring clause of the state
the scan leaves). -/
theorem full_coreR (hS : SkaPokeL) (hM : MonoLR) (hO : OptL) {s : SX} {pend : Noun} (hpend : JugOK pend) (hok : OkX s)
    (hP : InvP s) (sub f₁ f₂ : Noun) {q : Bell × LongB FinMap × JX FinMap Total.Regs × Noun}
    (hq : AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q)
    (hW1 : InvXW (M := FinMap) (H := Unit) libP RGN ({ s with long := q.2.1, jets := q.2.2.1 } : SX))
    (hI1 : InvXN (M := FinMap) (H := Unit) libP RGN ({ s with long := q.2.1, jets := q.2.2.1 } : SX))
    (hR1 : ColeRing q.2.2.1.cole) (hF1 : FlagsIn q.2.2.1.flags q.2.1.code)
    {p : Straight TM × SX}
    (h : compileStepF AP (optArm passesH) ({ s with long := q.2.1, jets := q.2.2.1 } : SX) q.1 true = some p)
    (gb ovo : Noun) :
    nock (C (Ovum.toNoun (Ovum.full sub (C f₁ f₂))) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateFullF =
      some (C (Prod.toNoun (Prod.ir q.1 p.1 q.2.2.2)) (coreNoun corB2 corB6 corLib p.2
        (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2)))))) := by
  obtain ⟨q', r, e, h1, h2, h3⟩ := step_coreR true hM hO hW1 hI1 hR1 hF1 h
    (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2))))
  rw [e]
  have hs3 := hS s pend hpend hok hP sub f₁ f₂ q hq
  have hget := nock_of_minkR (getByB_l2 libP (fun x => x) q.2.2.1.cole q.1 (A 0) [])
  have hnj := gateJetTest_no lib_l2 (unitNoun (fun x => x) (Treap.get q.2.2.1.cole q.1)) (C q.1.toNoun q.2.2.2)
    (C (A 1819047270) (C sub (C f₁ f₂))) gb ovo corB2 corB6
    (longNoun q.2.1 q.2.2.1 (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2))))) (A 0)
    (cacheNoun s.cache)
    (by
      cases Treap.get q.2.2.1.cole q.1 with
      | none => exact Or.inl rfl
      | some u => exact Or.inr ⟨u, rfl, has_empty u⟩)
  exact gateFull_run lib_l2 lib_ana lib_drvK lib_optK gb ovo corB2 corB6 sub (C f₁ f₂) (longNoun s.long s.jets pend)
    (A 0) (FinMap.toNoun Straight.toNoun s.cache.nary) (FinMap.toNoun Straight.toNoun s.cache.mono)
    (FinMap.toNoun FinMap.setNoun s.cache.sccs) (FinMap.toNoun Nomm.toNoun s.cache.rest.inl)
    (FinMap.toNoun NeedOrd.toNoun s.cache.rest.sure)
    key_empty ana_ska (plainArm_nock ska_plain ana) hs3 hget hnj
    drvK_scc (fastArm_nock scc_fast drvK) h1 mono_at (fun x => plainArm_nock mono_plain _) h2
    optK_opt (fastArm_nock opt_fast optK) h3

/-! ## The link at the pill's core -/

/-- **THE LINK OF `+poke` AT THE PILL'S CORE, asked at states with `RingInv`**: `Gate.PokeLinkCore` with one more
premise.  `RingInv` holds at every core the top's proof meets (`Top.KPR`). -/
def PokeLinkCoreR : Prop :=
  ∀ (lib : Lib) (s : SX) (pend ovo : Noun) (hpend : JugOK pend) (hok : OkX s) (hI : InvP s) (hR : RingInv s),
    ∀ r, pokeArm s pend ovo = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C Gen.Entry.fol0 (C ovo (coreNoun corB2 corB6 corLib s pend))) Gen.Entry.fol0 =
        some (Tone.zero (C r.1.toNoun (coreNoun corB2 corB6 corLib r.2.1 r.2.2)))

/-- The older text gives the new one. -/
theorem pokeLinkCoreR_of_core (hL : PokeLinkCore) : PokeLinkCoreR :=
  fun lib s pend ovo hpend hok hI _ => hL lib s pend ovo hpend hok hI

/-- **`PokeLinkCoreR` FROM THE LINKS OF THE CALLEES** (`Gate.pokeLinkCore_of` with the ring clause): at a `%dire`
the clause is that of the state; past the scan of a `%full` it is `Total.scanArmX_ring`.  "A bell with flags has
code" likewise: `OkX.flagsInT` of the state at a `%dire`, `Frame.scanArmX_flagsIn` past the scan of a `%full`. -/
theorem pokeLinkCoreR_of (hS : SkaPokeL) (hM : MonoLR) (hN : NaryLR) (hO : OptL) (hF : FastL) : PokeLinkCoreR := by
  intro lib s pend ovo hpend hok hI hR r hr gul tr
  rw [← ipokeBat_fol0]
  refine minkR_of_nock lib gul tr ?_
  obtain ⟨ov, ho, hv⟩ := validate_core hr
  rw [gate_skel]
  have e1 := gate_head gateSkel ovo corB2 corB6 (stNoun s pend) lib_val (gateArm_run vovumBat corLib) hv
  refine e1.trans ?_
  unfold pokeArm at hr
  rw [ho] at hr
  obtain ⟨⟨pr, s'⟩, hp, e⟩ := Option.map_eq_some_iff.mp hr
  cases e
  have hN0 : InvXN (M := FinMap) (H := Unit) libP RGN s := (hI.1.1.at (A 0)).n
  have hW0 : InvXW (M := FinMap) (H := Unit) libP RGN s := (hI.1.1.at (A 0)).w
  cases ov with
  | full sub f =>
    cases f with
    | atom a =>
      rw [pokeP_full_atom] at hp
      cases hp
    | cell f₁ f₂ =>
      have hp' : pokeSF AP (optArm passesH) s (Ovum.full sub (C f₁ f₂)) = some (pr, s') := hp
      simp only [pokeSF] at hp'
      obtain ⟨q, hq, hp'⟩ := Option.bind_eq_some_iff.mp hp'
      have hj : AP.jetRoot q.2.2.1 s.hot q.1 = none := rfl
      rw [hj] at hp'
      obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp'
      cases hp2
      -- the two invariants past the scan (as `Total.fullKeepsN`, `Total.fullKeepsW` have them)
      have hD1 := scanKeepsD _ (fastOK_N (envTop_registerFast softSpotP)) regsOK_N hN0.inv hq
      have hk' : scanArmX (envTop softSpotP) (jetX XN) foldP frozenP (anaFuel (envTop softSpotP) (regX XN)) bakeFuel
          XN sub (C f₁ f₂) s.long s.jets s.hot = some q := hq
      have hJ := hN0.inv.inv.inv
      obtain ⟨-, -, -, -, -, hold, -, -⟩ := scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hJ.flags hk'
      have hN1 : InvXN (M := FinMap) (H := Unit) libP RGN ({ s with long := q.2.1, jets := q.2.2.1 } : SX) :=
        ⟨hD1, hN0.nary⟩
      have hW1 : InvXW (M := FinMap) (H := Unit) libP RGN ({ s with long := q.2.1, jets := q.2.2.1 } : SX) :=
        ⟨⟨hD1, hW0.inv.sure⟩, wholeX_scan hold hJ.callsIn hN0.inv.naryK hW0.whole, hW0.dom, hW0.one⟩
      -- the ring clause past the scan
      have hR1 := (scanArmX_ring (envTop_registerFast softSpotP) (rgn_of_invP hI) hR.1 hR.2 hk').2
      -- a bell with flags has code, past the scan
      have hF1 : FlagsIn q.2.2.1.flags q.2.1.code := scanArmX_flagsIn hok hk'
      exact (gate_switch_full _ _).trans (full_coreR hS hM hO hpend hok hI sub f₁ f₂ hq hW1 hN1 hR1 hF1 hp1 _ _)
  | dire b m =>
    have hp' : pokeSF AP (optArm passesH) s (Ovum.dire b m) = some (pr, s') := hp
    simp only [pokeSF] at hp'
    obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp'
    cases hp2
    exact (gate_switch_dire _ _).trans (dire_coreR hM hN hO hW0 hN0 hR.2 hok.flagsInT b m hp1 pend _ _)
  | fast rs p =>
    rw [pokeP_fast] at hp
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hp
    cases e
    exact (gate_switch_fast _ _).trans (hF s pend hpend hok hI rs p q hq _ _)
  | jets p =>
    have hn : pokeP s (Ovum.jets p) = none := rfl
    rw [hn] at hp
    cases hp

/-! ## The top -/

/-- `Gate.link_in_dom_core` from the link asked at states with `RingInv`. -/
theorem link_in_dom_coreR (hL : PokeLinkCoreR) (D : PokeDom) {cr : Noun} (hc : CorIn cr) {st : SX}
    (hd : bridge.dec cr = some st) (hInv : InvP st) (hRing : RingInv st) {ov : Ovum}
    (hiss : Ska.Issued ov.toNoun) (hD : D.Dom st ov) :
    pokeN cr ov.toNoun = (pkFr bridge pokeP cr ov).map fun r => C r.1.toNoun r.2 := by
  have hok : OkX st := bridge.dec_ok cr st hd
  obtain ⟨r, hr⟩ := D.total st ov hInv hok hiss hD
  have e1 : pkFr bridge pokeP cr ov = some (r.1, bridge.enc cr ov r.1 r.2) := by
    unfold pkFr
    rw [hd]
    simp only [Option.bind_some, hr, Option.map_some]
  rw [e1, Option.map_some]
  obtain ⟨-, b2, b6, lib, pend, hj, rfl⟩ := shape_of_decX hd
  obtain ⟨rfl, rfl, rfl⟩ := core_of_reach hc.2.2 rfl
  have ha : pokeArm st pend ov.toNoun =
      some (r.1, r.2, pendNext pend st.jets.reg.core r.2.jets.reg.core ov r.1) := by
    rw [pokeArm_acc (D.acc st ov hInv hok hD), hr]
    rfl
  have hm := hL libP st pend ov.toNoun hj hok hInv hRing _ ha (A 0) []
  rw [pokeN_gate (by rw [cor_parts]; rfl), ipokeBat_fol0]
  exact nock_of_minkR hm

/-- `Gate.hpm_of_links_core` at the invariant `Top.KPR`: the link of the model's poke at every core with `KPR`. -/
theorem hpm_of_links_coreR (hL : PokeLinkCoreR) (D : PokeDom) :
    PokeModelAt (pkTop bridge a0P softSpotP foldP frozenP) KPR := by
  intro cr hc hI
  obtain ⟨st, hd, hK, hRing⟩ := hI
  have hInv : InvP st := hK.1
  rw [pkTop_eq]
  refine ⟨fun ov hout => ?_, fun b m r e => ?_⟩
  · have hiss := Ska.issued_of_outer hout
    by_cases hD : D.Dom st ov
    · exact link_in_dom_coreR hL D hc hd hInv hRing hiss hD
    · rw [D.crash cr st ov hc hd hInv hout hD, pk_out_dom D hd hInv hiss hD]
      rfl
  · have hiss := iss_dire b m
    by_cases hD : D.Dom st (Ovum.dire b m)
    · rw [link_in_dom_coreR hL D hc hd hInv hRing hiss hD, e]
      rfl
    · rw [pk_out_dom D hd hInv hiss hD] at e
      cases e

/-- **THE TOP FROM THE LINK OF `+poke` AT THE PILL'S CORE, ASKED AT STATES WITH `RingInv`**: `Ska.Full`.
`Gate.fullTopG` with the invariant `Top.KPR` of the cores (`kpr_start`, `direG_PR`) in the place of `Top.KP`. -/
theorem fullTopGR (hL : PokeLinkCoreR) : Ska.Full :=
  fullTopP ⟨KPR, HasCode, kpr_start, direG_PR Total.walkPreRest Total.walkPreNRest scOwed,
    hpm_of_links_coreR hL (domP Total.walkPreRest Total.walkPreNRest pokeOwed)⟩
    Total.walkPreRest Total.walkPreNRest

/-- **THE TOP FROM THE LINKS OF THE CALLEES OF THE GATE**, the two compile links asked where every value of
`call.cole` is a ring (`Gate.fullTopC` on `MonoLR`, `NaryLR`). -/
theorem fullTopCR (hS : SkaPokeL) (hM : MonoLR) (hN : NaryLR) (hO : OptL) (hF : FastL) : Ska.Full :=
  fullTopGR (pokeLinkCoreR_of hS hM hN hO hF)

/-- **The top on the weaker text of `+optimize`** (`Fast.fullTopC3'` on `MonoLR`, `NaryLR`): the link of
`+ska-poke`, the two compile links, and the link of `+optimize` asked of straights with `Total.OptOK`. -/
theorem fullTopC3R' (hS : SkaPokeL) (hM : MonoLR) (hN : NaryLR) (hC : Fast.OptCoreOK) : Ska.Full :=
  fullTopCR hS hM hN (Fast.optL' hC) Fast.fastL

end Formalization.Link.Ring

#print axioms Formalization.Link.Ring.step_coreR
#print axioms Formalization.Link.Ring.dire_coreR
#print axioms Formalization.Link.Ring.full_coreR
#print axioms Formalization.Link.Ring.pokeLinkCoreR_of
#print axioms Formalization.Link.Ring.hpm_of_links_coreR
#print axioms Formalization.Link.Ring.fullTopGR
#print axioms Formalization.Link.Ring.fullTopCR
#print axioms Formalization.Link.Ring.fullTopC3R'
