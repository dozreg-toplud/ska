import proofs.Link.Entries.Step
import proofs.Link.Poke.GateLink
import proofs.Link.State.CoreInvariant
import proofs.Link.State.OkX
import proofs.Total.InstanceX

/-!
# Linking the candidate `+poke` to the state model

`Entries.Step` describes the candidate's compile step. The entry gates take
a bell directly. A mono miss iterates the optimizer before pruning, and
both branches run switch conversion after pruning. The proofs below walk
the actual gate for any step satisfying this relation. To apply the result
to the top-level model, its compile step must realize the relation.

The analysis and fast branches read the long state independently of the
nary cache. The entry proof is parameterized by a compiler operation,
with obligations at the two places where the pill calls it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization.Link.PokeCore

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

abbrev Compile := Option Noun → SX → Bell → Bool → Option (Straight TM × SX)

noncomputable def registered (pend : Noun) : Option Noun → Noun
  | none => pend
  | some new => jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs new)))

noncomputable def poke (step : Compile) (s : SX) : Ovum → Option (Prod TM × SX)
  | .dire b m => (step none s b m).map fun p => (.ir b p.1 (A 0), p.2)
  | .full sub f => (AP.skaPoke sub f s.long s.jets s.hot).bind fun q =>
      (step (some q.2.2.2) { s with long := q.2.1, jets := q.2.2.1 } q.1 true).map fun p =>
        (.ir q.1 p.1 q.2.2.2, p.2)
  | .fast r p => (fastPokeN s r p).map fun q => (.nil, { s with jets := q.1, cache := q.2 })
  | .jets _ => none

/-- State hypotheses used by the three branches. In particular there
is no SCC or old calling convention in the compiler obligations. -/
structure Linked (step : Compile) (s : SX) (pend : Noun) : Prop where
  bake : ∃ lib, InvB lib s.long
  tidy : CodeTidy s.long.code
  dire : ∀ b m p, step none s b m = some p → Accepted (.dire b m) ∧ Entries.Step s pend b m p
  full : ∀ sub f₁ f₂ q, AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q →
    let t : SX := { s with long := q.2.1, jets := q.2.2.1 }
    ∀ p, step (some q.2.2.2) t q.1 true = some p → Entries.Step t (registered pend (some q.2.2.2)) q.1 true p

attribute [local irreducible] corB2 corB6 corLib optimizeContext ana layer2 monoA naryA optA skaA gateDireF gateFullF
  gateJetTest

/-- **THE `%dire` BRANCH AT THE PILL'S CORE**. -/
theorem dire_core {s : SX}
    (b : Bell) (m : Bool)
    {p : Straight TM × SX}
    (pend gb ovo : Noun) (h : Entries.Step s pend b m p) :
    nock (C (Ovum.toNoun (Ovum.dire b m)) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateDireF =
      some (C (Prod.toNoun (Prod.ir b p.1 (A 0))) (coreNoun corB2 corB6 corLib p.2 pend)) := by
  obtain ⟨x, c, e, h2, h3⟩ := h.run
  rw [e]
  have hrun := gateDire_run lib_optimizeContext gb ovo corB2 corB6 b.toNoun m (jetsNoun s.jets pend) (memoNoun s.long.memo)
    (codeNoun s.long.code) (callsNoun s.long)
    (C (FinMap.toNoun FinMap.setNoun s.long.vars) (FinMap.toNoun (fun (e : VarEntry FinMap) => e.seek.toNoun) s.long.code)) (A 0)
    (FinMap.toNoun Straight.toNoun s.cache.nary) (FinMap.toNoun Straight.toNoun s.cache.mono)
    (FinMap.toNoun FinMap.setNoun s.cache.sccs) (FinMap.toNoun Nomm.toNoun s.cache.rest.inl)
    (FinMap.toNoun NeedOrd.toNoun s.cache.rest.sure)
    (FinMap.toNoun FinMap.setNoun s.cache.rest.live) (FinMap.toNoun NeedOrd.toNoun s.cache.rest.shapes)
    mono_at (fun x => plainArm_nock mono_plain _)
    nary_at (fun x => plainArm_nock nary_plain _) h2 optimizeContext_opt (plainArm_nock opt_plain optimizeContext) h3
  exact hrun

/-- **THE `%full` BRANCH AT THE PILL'S CORE**, past the scan. -/
theorem full_core (hS : SkaPokeLink) {s : SX} {pend : Noun} (hpend : JugOK pend) (hok : OkX s)
    (hP : ∃ lib, InvB lib s.long) (sub f₁ f₂ : Noun) {q : Bell × LongB FinMap × JX FinMap Total.Regs × Noun}
    (hq : AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q)
    {p : Straight TM × SX}
    (h : Entries.Step ({ s with long := q.2.1, jets := q.2.2.1 } : SX)
      (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2)))) q.1 true p)
    (gb ovo : Noun) :
    nock (C (Ovum.toNoun (Ovum.full sub (C f₁ f₂))) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateFullF =
      some (C (Prod.toNoun (Prod.ir q.1 p.1 q.2.2.2)) (coreNoun corB2 corB6 corLib p.2
        (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2)))))) := by
  obtain ⟨x, c, e, h2, h3⟩ := h.run
  rw [e]
  have hs3 := hS s pend hpend hok hP sub f₁ f₂ q hq
  have hget := nock_of_minkR (getByB_link libP Ring.toNoun q.2.2.1.cole q.1 (A 0) [])
  have hnj := gateJetTest_no lib_layer2 (unitNoun Ring.toNoun (Treap.get q.2.2.1.cole q.1)) (C q.1.toNoun q.2.2.2)
    (C (A 1819047270) (C sub (C f₁ f₂))) gb ovo corB2 corB6
    (longNoun q.2.1 q.2.2.1 (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2))))) (A 0)
    (cacheNoun s.cache)
    (by
      cases Treap.get q.2.2.1.cole q.1 with
      | none => exact Or.inl rfl
      | some u => exact Or.inr ⟨u.toNoun, rfl, has_empty u.toNoun⟩)
  exact gateFull_run lib_layer2 lib_ana lib_optimizeContext gb ovo corB2 corB6 sub (C f₁ f₂) (longNoun s.long s.jets pend)
    (A 0) (FinMap.toNoun Straight.toNoun s.cache.nary) (FinMap.toNoun Straight.toNoun s.cache.mono)
    (FinMap.toNoun FinMap.setNoun s.cache.sccs) (FinMap.toNoun Nomm.toNoun s.cache.rest.inl)
    (FinMap.toNoun NeedOrd.toNoun s.cache.rest.sure)
    (FinMap.toNoun FinMap.setNoun s.cache.rest.live) (FinMap.toNoun NeedOrd.toNoun s.cache.rest.shapes)
    key_empty ana_ska (plainArm_nock ska_plain ana) hs3 hget hnj
    mono_at (fun x => plainArm_nock mono_plain _) h2
    optimizeContext_opt (plainArm_nock opt_plain optimizeContext) h3

/-! ## The link at the pill's core -/

variable {step : Compile} {s : SX} {ov : Ovum} {p : Prod TM} {t : SX} {cr : Noun}

theorem valid {pend : Noun} (h : Linked step s pend) (hp : poke step s ov = some (p,t)) :
    validOvum? ov.toNoun = some ov := by
  apply validOvum_of
  · apply ovumOf?_acc
    cases ov with
    | full sub f =>
      cases f with
      | atom a => cases hp
      | cell a b => exact ⟨a,b,rfl⟩
    | dire b m =>
      obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp hp
      exact (h.dire b m q hq).1
    | fast => trivial
    | jets => cases hp
  · intro r x he
    subst ov
    cases hs : FastM.fastShape x with
    | true => rfl
    | false =>
      have hn : poke step s (.fast r x) = none := pillPoke_fast_ill s r hs
      rw [hn] at hp
      cases hp

theorem gate (hS : SkaPokeLink) (hF : FastBranchLink)
    (pend : Noun) (h : Linked step s pend) (hj : JugOK pend) (hok : OkX s)
    (hp : poke step s ov = some (p,t)) :
    nock (C ipokeBat (C ov.toNoun (coreNoun corB2 corB6 corLib s pend))) ipokeBat =
      some (C p.toNoun (coreNoun corB2 corB6 corLib t
        (pendNext pend s.jets.reg.core.jugNoun t.jets.reg.core.jugNoun ov p))) := by
  have hf : Gen.Ovum.formula0 = vovumBat := by kernel_rfl
  have hd : fits Gen.Ovum.store Gen.Ovum.validate_ovum_context corLib := by prove_fits_constant
  have hv := Gen.Ovum.«s4/validate-ovum».link libP hd _ _ (valid h hp) (A 0) []
  rw [hf] at hv
  rw [gate_skel]
  refine (gate_head gateSkel _ corB2 corB6 (stNoun s pend) lib_val (gateArm_run vovumBat corLib)
    (nock_of_minkR hv)).trans ?_
  cases ov with
  | full sub f =>
    cases f with
    | atom a => cases hp
    | cell a b =>
      rw [poke] at hp
      obtain ⟨q,hq,hqr⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp hqr
      cases he
      exact (gate_switch_full _ _).trans
        (full_core hS hj hok h.bake sub a b hq (h.full sub a b q hq r hr) _ _)
  | dire b m =>
    obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact (gate_switch_dire _ _).trans (dire_core b m pend _ _ ((h.dire b m r hr).2))
  | fast r x =>
    obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact (gate_switch_fast _ _).trans (hF s pend hj hok r x q hq _ _)
  | jets => cases hp

theorem returns (hS : SkaPokeLink) (hF : FastBranchLink)
    (hc : CorIn cr) (hd : bridge.dec cr = some s) (h : Linked step s (pendOf cr))
    (hp : poke step s ov = some (p,t)) :
    pokeN cr ov.toNoun = some (C p.toNoun (bridge.enc cr ov p t)) := by
  obtain ⟨hok, b2, b6, lib, pend, hj, rfl⟩ := shape_of_decX hd
  obtain ⟨rfl, rfl, rfl⟩ := core_of_reach hc.2.2 rfl
  rw [pokeN_gate (by rw [cor_parts]; rfl)]
  exact gate hS hF pend h hj hok hp

theorem pokeAt (hS : SkaPokeLink) (hF : FastBranchLink)
    (hc : CorIn cr) (hd : bridge.dec cr = some s) (h : Linked step s (pendOf cr))
    (ha : ∀ sub a b, ∃ r, poke step s (.full sub (C a b)) = some r) :
    PokeAt (pkFr bridge (poke step)) cr := by
  constructor
  · intro ov ho
    unfold pkFr
    rw [hd, Option.bind_some]
    cases hp : poke step s ov with
    | some r => exact returns hS hF hc hd h hp
    | none =>
      rcases Assembly.outer_ovum ho with ⟨sub,f,rfl⟩ | ⟨r,x,rfl⟩
      · cases f with
        | atom a => exact pokeN_full_atom hc sub a
        | cell a b =>
          obtain ⟨_,he⟩ := ha sub a b
          rw [he] at hp
          cases hp
      · exact fastCrash_of_rest fastRollCrashes cr s r x hc hd h.tidy hp
  · intro b m r e
    unfold pkFr at e
    rw [hd, Option.bind_some] at e
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp e
    exact returns hS hF hc hd h hq

end Formalization.Link.PokeCore
