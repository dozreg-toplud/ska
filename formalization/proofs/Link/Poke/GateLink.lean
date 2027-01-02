import proofs.Link.Poke.GateNock
import proofs.Link.State.FastCrash
import proofs.Link.Compile.MemLink
import proofs.Link.SccOf.Whole
import proofs.Link.Poke.OvumPoke
import proofs.Link.Analysis.ColeUpd
import proofs.generated.Link.Ovum.SecondFact

/-!
# The gate `s2/poke/$` at the pill's core: the arms resolved, the library calls proved

`GateNock.lean` walks the gate on any `lib` with the arms of the callees as hypotheses.  Here `lib` is the pill's
`corLib` (`proofs/Link/State/Bridge.lean`; it is `Compiler.vcore`), and every "the arm stands at its axis" and
"the arm builds the gate `[formula bunt core]`" is a fact of the kernel:

* `lib_optimizeContext`, `lib_compileSccContext`, `lib_ana`, `lib_layer2`: the four cores under `corLib` that the gate reads;
* the arms `skaA` (`+ska-poke`, arm 20 of `ana`), `crA` (`+ska-cole-restore`, 174), `ujA` (`+uni-ju`, 1404),
  `djA` (`+dif-ju`, 6142), `sccA` (`+scc-of`, arm 6111 of `compileSccContext`), `monoA`, `naryA` (`+compiled-mono`,
  `+compiled-nary`, arms 10 and 11 of the core `[corB6 state corLib]`), `optA` (`+optimize`, arm 2941 of `optimizeContext`),
  each with its shape (`Link.FastArm` or `Link.PlainArm`), so that its gate is `[XFol XBunt core]`;
* the formulas of the tables where a row exists: `sccFol_eq` (`Gen.CompileScc`'s `s6/scc-of/$`).

The library calls of the gate itself are proved here: `key:by` of the empty `jets-hot` (`key_empty`), `has:by` of it
(`has_empty`), `get:by` of `call.cole.jets` (`Link.getByB_link`), and `+validate-ovum` (`validate_core`, from the
generated `Gen.Ovum.«s4/validate-ovum».link`), `+scc-of` (`sccOf_core`, from `Link.sccOf_link_compileSccContext`).
The test of the jetted root of a `%full` answers no, as the model's `Total.jetRootN` does:
`jets-hot` is empty.

THE FIVE LARGE CALLEES of the gate enter its walk as statements, and this file states three of them:
`SkaPokeLink` (the link of `+ska-poke`), `OptimizeLink` (the link of `+optimize`) and `FastBranchLink` (the
`%fast` branch).  The two others, `CompiledMonoLink` and `CompiledNaryLink`, are stated in
`proofs/Link/State/PokeLink.lean`, where the link of `+poke` is proved from the five.  All five are
theorems: `skaPokeLink` (`proofs/Link/Analysis/SkaPokeLinkProved.lean`), `optimizeLink`
(`proofs/Link/Poke/OptNock.lean`), `fastBranchLink` (`proofs/Link/Poke/FastBranchLink.lean`),
`compiledMonoLink` and `compiledNaryLink` (`proofs/Link/Mono/CompiledLinksProved.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization.Link.Gate

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link Formalization.SkaModel.Top
open Formalization.Compiler.FastC

/-! ## The cores under `corLib` -/

/-- The core of `+optimize`: axis 3 of `corLib`. -/
noncomputable def optimizeContext : Noun := (slot? 3 corLib).getD (A 0)

theorem lib_optimizeContext : slot? 3 corLib = some optimizeContext := by kernel_rfl
theorem lib_compileSccContext : slot? 7 corLib = some compileSccContext := by kernel_rfl
theorem lib_ana : slot? 63 corLib = some ana := by kernel_rfl
theorem lib_layer2 : slot? 262143 corLib = some layer2 := by kernel_rfl
theorem lib_val : slot? 170 corLib = some (gateArm vovumBat) := by rw [corLib_vcore]; exact vcore_ovum

/-! ## The arms -/

noncomputable section Arms

/-- `+ska-poke`: arm 20 of `ana`. -/
def skaA : Noun := (slot? 20 ana).getD (A 0)
/-- `+scc-of`: arm 6111 of `compileSccContext`. -/
def sccA : Noun := (slot? 6111 compileSccContext).getD (A 0)
/-- `+compiled-mono`: arm 6 of the battery `corB6`. -/
def monoA : Noun := (slot? 6 corB6).getD (A 0)
/-- `+compiled-nary`: arm 7 of the battery `corB6`. -/
def naryA : Noun := (slot? 7 corB6).getD (A 0)
/-- `+optimize`: arm 2941 of `optimizeContext`. -/
def optA : Noun := (slot? 2941 optimizeContext).getD (A 0)

/-- The formula of the gate of `+ska-poke`. -/
def skaFol : Noun := plainBody skaA
/-- The formula of the gate of `+scc-of`. -/
def sccFol : Noun := fastBody sccA
/-- The formula of the gate of `+compiled-mono`. -/
def monoFol : Noun := plainBody monoA
/-- The formula of the gate of `+compiled-nary`. -/
def naryFol : Noun := plainBody naryA
/-- The formula of the gate of `+optimize`. -/
def optFol : Noun := fastBody optA

end Arms

/-- `+ev-fuel`, the fuel that `+poke` passes to `+ska-poke`. -/
theorem ana_evFuel : slot? 374 ana = some (C (A 1) (A 200000)) := by kernel_rfl

theorem ana_ska : slot? 20 ana = some skaA := by kernel_rfl
theorem compileSccContext_scc : slot? 6111 compileSccContext = some sccA := by kernel_rfl
theorem b6_mono : slot? 6 corB6 = some monoA := by kernel_rfl
theorem b6_nary : slot? 7 corB6 = some naryA := by kernel_rfl
theorem optimizeContext_opt : slot? 2941 optimizeContext = some optA := by kernel_rfl

theorem ska_plain : PlainArm skaA := by unfold PlainArm plainBunt plainBody skaA; kernel_rfl
theorem scc_fast : FastArm sccA := by unfold FastArm fastBunt fastBody sccA; kernel_rfl
theorem mono_plain : PlainArm monoA := by unfold PlainArm plainBunt plainBody monoA; kernel_rfl
theorem nary_plain : PlainArm naryA := by unfold PlainArm plainBunt plainBody naryA; kernel_rfl
theorem opt_fast : FastArm optA := by unfold FastArm fastBunt fastBody optA optimizeContext; kernel_rfl

theorem mono_at (x : Noun) : slot? 10 (C corB6 x) = some monoA := by
  rw [← b6_mono]; simp [slot?, axisPath, axisPathFuel, slotAtPath]
theorem nary_at (x : Noun) : slot? 11 (C corB6 x) = some naryA := by
  rw [← b6_nary]; simp [slot?, axisPath, axisPathFuel, slotAtPath]

/-- The formula of the gate of `+scc-of` is the formula of the row `s6/scc-of/$` of the table `CompileScc`. -/
theorem sccFol_eq : sccFol = Gen.CompileScc.store.env Gen.CompileScc.«s6/scc-of/$».row.f := by
  unfold sccFol fastBody sccA; kernel_rfl

/-! ## The library calls of the gate, and the two callees with a link -/

/-- `~(key by jets-hot.state)` at the empty `jets-hot`. -/
theorem key_empty : nock (C by.battery (C (A 0) layer2)) by.key.arm = some (A 0) := by
  have h := keyByT_link (κ := Bell) (ν := Unit) libP (fun _ => A 0) (Treap.empty : FinMap Bell Unit) (A 0) []
  have e := nock_of_minkR h
  have e1 : Treap.toNoun (fun _ : Unit => A 0) (Treap.empty : FinMap Bell Unit) = A 0 :=
    State.toNoun_empty _
  have e2 : Treap.setNoun (keySetT (Treap.empty : FinMap Bell Unit)) = A 0 := by
    show FinMap.unMap ((keySetT (Treap.empty : FinMap Bell Unit)).toNoun fun _ => A 0) = A 0
    rw [State.toNoun_of_none (fun _ => rfl)]
    rfl
  rw [e1, e2] at e
  exact e

/-- **`+validate-ovum` at the pill's core**: where `pokeArm` returns, the ovum that it reads. -/
theorem validate_core {s : SX} {pend ovo : Noun} {r : _} (h : pokeArm s pend ovo = some r) :
    ∃ ov, ovumOf? ovo = some ov ∧ nock (C vovumBat (C ovo corLib)) vovumBat = some ov.toNoun := by
  obtain ⟨ov, hv, ho⟩ := validOvum_of_pokeArm h
  have hf : Gen.Ovum.formula0 = vovumBat := by kernel_rfl
  have hd : fits Gen.Ovum.store Gen.Ovum.validate_ovum_context corLib := by prove_fits_constant
  have e := Gen.Ovum.«s4/validate-ovum».link libP hd ovo ov hv (A 0) []
  rw [hf] at e
  exact ⟨ov, ho, nock_of_minkR e⟩

/-- `(~(has by jets-hot.state) u.rin)` at the empty `jets-hot`: no. -/
theorem has_empty (u : Noun) :
    nock (C by.has.battery (C u (C by.battery (C (A 0) layer2)))) by.has.battery = some (A 1) := by
  have h := hasByT_link (κ := Noun) (ν := Unit) libP (fun _ => A 0) (Treap.empty : FinMap Noun Unit) u (A 0) []
  have e := nock_of_minkR h
  have e1 : Treap.toNoun (fun _ : Unit => A 0) (Treap.empty : FinMap Noun Unit) = A 0 :=
    State.toNoun_empty _
  rw [e1] at e
  exact e

/-- **`+scc-of` at the pill's core** (`Link.sccOf_link_compileSccContext`). -/
theorem sccOf_core {b : Bell} {L : LongB FinMap} {sccs : FinMap Bell (FinMap Bell Unit)}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hin : CallsIn L.code)
    (h : sccArmF (sccFuelX b L sccs) b L sccs = some q) :
    nock (C sccFol (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) compileSccContext)) sccFol =
      some (C (FinMap.setNoun q.1) (FinMap.toNoun FinMap.setNoun q.2)) := by
  rw [sccFol_eq]
  exact nock_of_minkR (sccOf_link_compileSccContext libP compileSccContext_dso_fits b L sccs q hin h (A 0) [])

/-! ## The statements of three callee links -/

/-- The arms of the poke's model at the data of the pill (`pillPoke = pokeSF AP (optArm passesH)`). -/
noncomputable abbrev AP : Arms FinMap TM (JX FinMap Total.Regs) Unit (CRX FinMap) :=
  armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen

/-- A state with `sccs.cache` written (the state that `+compiled-mono` / `+compiled-nary` see). -/
def wsccs (st : SX) (x : FinMap Bell (FinMap Bell Unit)) : SX := { st with cache := { st.cache with sccs := x } }

/-- **The link of `+ska-poke`** (arm 20 of `ana`).  On the sample
`[[&+sub fol] long-ska ~(key by jets-hot)]` at the state of the poke: the product `[[func new] long-ska]` is the
noun of the model's, with `pend.jets` as `Jug.pendNext` has it on a `%full`. -/
def _root_.Formalization.Link.SkaPokeLink : Prop :=
  ∀ (s : SX) (pend : Noun), JugOK pend → OkX s → InvP s → ∀ (sub f₁ f₂ : Noun) q,
    AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q →
    nock (C skaFol (C (C (C (C (A 0) sub) (C f₁ f₂)) (C (longNoun s.long s.jets pend) (C (A 0) (A 200000)))) ana)) skaFol =
      some (C (C q.1.toNoun q.2.2.2) (longNoun q.2.1 q.2.2.1
        (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2))))))

/-- **The link of `+optimize`** (arm 2941 of `optimizeContext`), on the straight that `+compiled-mono` / `+compiled-nary` returned at a state with the two invariants (`InvXN`
gives `OptOK`, so `Opt.NoLti`, of a straight found in `nary.cache`). -/
def _root_.Formalization.Link.OptimizeLink : Prop :=
  ∀ (st : SX), InvXW (M := FinMap) (H := Unit) libP st → InvXN (M := FinMap) (H := Unit) libP st → ∀ (b : Bell) q,
    sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q →
    ∀ (m : Bool) r, (if m then compiledMono AP (wsccs st q.2) b q.1 else compiledNary AP (wsccs st q.2) b q.1) = some r →
    ∀ out, optArm passesH r.1 = some out →
      nock (C optFol (C (Straight.toNoun r.1) optimizeContext)) optFol = some (Straight.toNoun out)

/-! ## The compile step, `%dire`, `%full` at the pill's core -/

attribute [local irreducible] corB2 corB6 corLib optimizeContext compileSccContext ana layer2 monoA naryA sccA optA skaA gateDireF gateFullF
  gateJetTest

/-! ## The `%fast` branch, and the link at the pill's core -/

/-- **The `%fast` branch at the pill's core**: where the model's `%fast` branch
returns, the Nock of the branch `gateFastF` (`FastC.fsB`) returns `[~ ..poke]` with the model's new `jets` and
cache, and `pend.jets` as `Jug.pendNext` has it.  The walk of the branch from its callees is
`Gate.gateFast_run`, `Gate.fsRoll_some`, `Gate.gateFastU_keep`, `Gate.gateFastU_reset`. -/
def _root_.Formalization.Link.FastBranchLink : Prop :=
  ∀ (s : SX) (pend : Noun), JugOK pend → OkX s → InvP s → ∀ (rs : Bool) (p : Noun) q, fastPokeN s rs p = some q →
    ∀ (gb ovo : Noun),
      nock (C (Ovum.toNoun (Ovum.fast rs p)) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateFastF =
        some (C (A 0) (coreNoun corB2 corB6 corLib ({ s with jets := q.1, cache := q.2 } : SX)
          (pendNext pend s.jets.reg.core.jugNoun q.1.reg.core.jugNoun (Ovum.fast rs p) (Prod.nil : Prod TM))))

end Formalization.Link.Gate
