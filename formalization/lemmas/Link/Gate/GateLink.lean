import lemmas.Link.Gate.GateNock
import lemmas.Link.State.FastCrash
import lemmas.Link.Drv.MemLink
import lemmas.Link.Sco.Whole
import lemmas.Link.Mold.OvumPoke
import lemmas.Link.Mold.ColeUpd
import lemmas.Link.Gen.Ovum.L2

/-!
# The gate `s2/poke/$` at the pill's core: the arms resolved, the library calls paid (track GATE, run one)

`GateNock.lean` walks the gate on any `lib` with the arms of the callees as hypotheses.  Here `lib` is the pill's
`corLib` (`lemmas/Link/State/Bridge.lean`; it is `Compiler.vcore`), and every "the arm stands at its axis" and
"the arm builds the gate `[formula bunt core]`" is a fact of the kernel:

* `lib_optK`, `lib_drvK`, `lib_ana`, `lib_l2`: the four cores under `corLib` that the gate reads;
* the arms `skaA` (`+ska-poke`, arm 20 of `ana`), `crA` (`+ska-cole-restore`, 174), `ujA` (`+uni-ju`, 1404),
  `djA` (`+dif-ju`, 766), `sccA` (`+scc-of`, arm 6111 of `drvK`), `monoA`, `naryA` (`+compiled-mono`,
  `+compiled-nary`, arms 10 and 11 of the core `[corB6 state corLib]`), `optA` (`+optimize`, arm 2941 of `optK`),
  each with its shape (`Link.FastArm` or `Link.PlainArm`), so that its gate is `[XFol XBunt core]`;
* the formulas of the tables where a row exists: `sccFol_eq` (`Gen.Drv`'s `s6/scc-of/$`).

The library calls of the gate itself are paid: `key:by` of the empty `jets-hot` (`key_empty`), `has:by` of it
(`has_empty`), `get:by` of `call.cole.jets` (`Link.getByB_l2`), and `+validate-ovum` (`validate_core`, from the
generated `Gen.Ovum.«s4/validate-ovum».l2`), `+scc-of` (`sccOf_core`, from track SCO's `Link.sccOf_link_drvK`).
The test of the jetted root of a `%full` (Hoon 10083, 10084) answers no, as the model's `Total.jetRootN` does:
`jets-hot` is empty.

THE CALLEES THAT HAVE NO CLOSED LINK enter as five named statements, each with its exact text and an owner
(`S/gate/CALLEE-TEXTS.md`): `SkaPokeL` (G2, `+ska-poke`: track ANA), `MonoL`, `NaryL` (G5, G6, `+compiled-mono`,
`+compiled-nary`: track DRV), `OptL` (G7, `+optimize`: track FAST for the equation to `optArm passesH`), `FastL`
(G8 to G10, the `%fast` branch: track FAST).  The side condition of `MonoL`, `NaryL`, `OptL` is the pair of
invariants `Total.InvXW libP RGN`, `Total.InvXN libP RGN` of the state the callee sees; both are paid here at both
call sites (fields `w`, `n` of the joint invariant under `InvP` on a `%dire`; `Total.scanKeepsD`,
`Total.wholeX_scan` past the scan of a `%full`).

* `step_core`, `dire_core`, `full_core`: the compile step and the two branches at the pill's core, on the
  bridge's nouns (`Frame.stNoun`, `Frame.coreNoun`), from the model's equations.
* **`PokeLinkCore`**: the text of `Top.PokeLink` at the core `[corB2 corB6 state corLib]`;
  `pokeLinkCore_of_link : PokeLink → PokeLinkCore`.
* **`pokeLinkCore_of : SkaPokeL → MonoL → NaryL → OptL → FastL → PokeLinkCore`**.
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
noncomputable def optK : Noun := (slot? 3 corLib).getD (A 0)

theorem lib_optK : slot? 3 corLib = some optK := by kernel_rfl
theorem lib_drvK : slot? 7 corLib = some drvK := by kernel_rfl
theorem lib_ana : slot? 63 corLib = some ana := by kernel_rfl
theorem lib_l2 : slot? 262143 corLib = some layer2 := by kernel_rfl
theorem lib_val : slot? 170 corLib = some (gateArm vovumBat) := by rw [corLib_vcore]; exact vcore_ovum

/-! ## The arms -/

noncomputable section Arms

/-- `+ska-poke`: arm 20 of `ana`. -/
def skaA : Noun := (slot? 20 ana).getD (A 0)
/-- `+ska-cole-restore`: arm 174 of `ana`. -/
def crA : Noun := (slot? 174 ana).getD (A 0)
/-- `+uni-ju`: arm 1404 of `ana`. -/
def ujA : Noun := (slot? 1404 ana).getD (A 0)
/-- `+dif-ju`: arm 766 of `ana`. -/
def djA : Noun := (slot? 766 ana).getD (A 0)
/-- `+scc-of`: arm 6111 of `drvK`. -/
def sccA : Noun := (slot? 6111 drvK).getD (A 0)
/-- `+compiled-mono`: arm 6 of the battery `corB6`. -/
def monoA : Noun := (slot? 6 corB6).getD (A 0)
/-- `+compiled-nary`: arm 7 of the battery `corB6`. -/
def naryA : Noun := (slot? 7 corB6).getD (A 0)
/-- `+optimize`: arm 2941 of `optK`. -/
def optA : Noun := (slot? 2941 optK).getD (A 0)

/-- The formula of the gate of `+ska-poke`. -/
def skaFol : Noun := plainBody skaA
/-- The formula of the gate of `+ska-cole-restore`. -/
def crFol : Noun := plainBody crA
/-- The formula of the gate maker `+uni-ju`. -/
def ujFol : Noun := plainBody ujA
/-- The formula of the gate maker `+dif-ju`. -/
def djFol : Noun := plainBody djA
/-- The formula of the gate of `+scc-of`. -/
def sccFol : Noun := fastBody sccA
/-- The formula of the gate of `+compiled-mono`. -/
def monoFol : Noun := plainBody monoA
/-- The formula of the gate of `+compiled-nary`. -/
def naryFol : Noun := plainBody naryA
/-- The formula of the gate of `+optimize`. -/
def optFol : Noun := fastBody optA

end Arms

theorem ana_ska : slot? 20 ana = some skaA := by kernel_rfl
theorem ana_cr : slot? 174 ana = some crA := by kernel_rfl
theorem ana_uj : slot? 1404 ana = some ujA := by kernel_rfl
theorem ana_dj : slot? 766 ana = some djA := by kernel_rfl
theorem drvK_scc : slot? 6111 drvK = some sccA := by kernel_rfl
theorem b6_mono : slot? 6 corB6 = some monoA := by kernel_rfl
theorem b6_nary : slot? 7 corB6 = some naryA := by kernel_rfl
theorem optK_opt : slot? 2941 optK = some optA := by kernel_rfl

theorem ska_plain : PlainArm skaA := by unfold PlainArm plainBunt plainBody skaA; kernel_rfl
theorem cr_plain : PlainArm crA := by unfold PlainArm plainBunt plainBody crA; kernel_rfl
theorem uj_plain : PlainArm ujA := by unfold PlainArm plainBunt plainBody ujA; kernel_rfl
theorem dj_plain : PlainArm djA := by unfold PlainArm plainBunt plainBody djA; kernel_rfl
theorem scc_fast : FastArm sccA := by unfold FastArm fastBunt fastBody sccA; kernel_rfl
theorem mono_plain : PlainArm monoA := by unfold PlainArm plainBunt plainBody monoA; kernel_rfl
theorem nary_plain : PlainArm naryA := by unfold PlainArm plainBunt plainBody naryA; kernel_rfl
theorem opt_fast : FastArm optA := by unfold FastArm fastBunt fastBody optA optK; kernel_rfl

theorem mono_at (x : Noun) : slot? 10 (C corB6 x) = some monoA := by
  rw [← b6_mono]; simp [slot?, axisPath, axisPathFuel, slotAtPath]
theorem nary_at (x : Noun) : slot? 11 (C corB6 x) = some naryA := by
  rw [← b6_nary]; simp [slot?, axisPath, axisPathFuel, slotAtPath]

/-- The formula of the gate of `+scc-of` is the formula of the row `s6/scc-of/$` of the table `Drv`. -/
theorem sccFol_eq : sccFol = Gen.Drv.st.env Gen.Drv.«s6/scc-of/$».row.f := by
  unfold sccFol fastBody sccA; kernel_rfl

/-! ## The library calls of the gate, and the two callees with a link -/

/-- `~(key by jets-hot.state)` at the empty `jets-hot`. -/
theorem key_empty : nock (C by.battery (C (A 0) layer2)) by.key.arm = some (A 0) := by
  have h := keyByT_l2 (κ := Bell) (ν := Unit) libP (fun _ => A 0) (Treap.empty : FinMap Bell Unit) (A 0) []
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
  have hf : Gen.Ovum.fol0 = vovumBat := by kernel_rfl
  have hd : den Gen.Ovum.st Gen.Ovum.validate_ovum_ctxK corLib := by den_fitH
  have e := Gen.Ovum.«s4/validate-ovum».l2 libP hd ovo ov hv (A 0) []
  rw [hf] at e
  exact ⟨ov, ho, nock_of_minkR e⟩

/-- `(~(has by jets-hot.state) u.rin)` at the empty `jets-hot`: no. -/
theorem has_empty (u : Noun) :
    nock (C by.has.battery (C u (C by.battery (C (A 0) layer2)))) by.has.battery = some (A 1) := by
  have h := hasByT_l2 (κ := Noun) (ν := Unit) libP (fun _ => A 0) (Treap.empty : FinMap Noun Unit) u (A 0) []
  have e := nock_of_minkR h
  have e1 : Treap.toNoun (fun _ : Unit => A 0) (Treap.empty : FinMap Noun Unit) = A 0 :=
    State.toNoun_empty _
  rw [e1] at e
  exact e

/-- **`+scc-of` at the pill's core** (track SCO's `Link.sccOf_link_drvK`). -/
theorem sccOf_core {b : Bell} {L : LongB FinMap} {sccs : FinMap Bell (FinMap Bell Unit)}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hin : CallsIn L.code)
    (h : sccArmF (sccFuelX b L sccs) b L sccs = some q) :
    nock (C sccFol (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) drvK)) sccFol =
      some (C (FinMap.setNoun q.1) (FinMap.toNoun FinMap.setNoun q.2)) := by
  rw [sccFol_eq]
  exact nock_of_minkR (sccOf_link_drvK libP drvK_dso_den b L sccs q hin h (A 0) [])

/-! ## The callee links that are owed, as named statements -/

/-- The library of the section is the pill's, in this file only (as in `PokeArm.lean`). -/
local instance libAtL : LibAt libP := ⟨⟩

/-- The arms of the poke's model at the data of the pill (`pokeP = pokeSF AP (optArm passesH)`). -/
noncomputable abbrev AP : Arms FinMap TM (JX FinMap Total.Regs) Unit (CRX FinMap) :=
  armsI a0P (envTop softSpotP) foldP frozenP

/-- A state with `sccs.cache` written (the state that `+compiled-mono` / `+compiled-nary` see). -/
def wsccs (st : SX) (x : FinMap Bell (FinMap Bell Unit)) : SX := { st with cache := { st.cache with sccs := x } }

/-- **(G2) THE LINK OF `+ska-poke`** (arm 20 of `ana`; owner: track ANA).  On the sample
`[[&+sub fol] long-ska ~(key by jets-hot)]` at the state of the poke: the product `[[func new] long-ska]` is the
noun of the model's, with `pend.jets` as `Jug.pendNext` has it on a `%full`. -/
def SkaPokeL : Prop :=
  ∀ (s : SX) (pend : Noun), JugOK pend → OkX s → InvP s → ∀ (sub f₁ f₂ : Noun) q,
    AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q →
    nock (C skaFol (C (C (C (C (A 0) sub) (C f₁ f₂)) (C (longNoun s.long s.jets pend) (A 0))) ana)) skaFol =
      some (C (C q.1.toNoun q.2.2.2) (longNoun q.2.1 q.2.2.1
        (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2))))))

/-- **(G5) THE LINK OF `+compiled-mono`** (arm 10 of the core `[corB6 state corLib]`; owner: track DRV).  At a state
with the invariants `Total.InvXW` (`InvXD` with (WHOLE), (SURE-DOM), the no-lax `sure.cache`) and `Total.InvXN`
(`InvXD` with (OPT-INV) of `nary.cache`), after `+scc-of` of the bell wrote `sccs.cache`: the product
`[straight cache]` is the noun of the model's `compiledMono`.  Both invariants are paid at the two call sites
(`pokeLinkCore_of`): a text at `InvXD` alone would ask more than the owner's theorem can give
(`S/gate/REFUTE-FIVE.md`). -/
def MonoL : Prop :=
  ∀ (st : SX), InvXW (M := FinMap) (H := Unit) libP RGN st → InvXN (M := FinMap) (H := Unit) libP RGN st → ∀ (b : Bell) q,
    sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q →
    ∀ (pend : Noun) r, compiledMono AP (wsccs st q.2) b q.1 = some r →
      nock (C monoFol (C (C b.toNoun (FinMap.setNoun q.1)) (C corB6 (C (stNoun (wsccs st q.2) pend) corLib))))
        monoFol = some (C (Straight.toNoun r.1) (cacheNoun r.2))

/-- **(G6) THE LINK OF `+compiled-nary`** (arm 11 of the core `[corB6 state corLib]`; owner: track DRV). -/
def NaryL : Prop :=
  ∀ (st : SX), InvXW (M := FinMap) (H := Unit) libP RGN st → InvXN (M := FinMap) (H := Unit) libP RGN st → ∀ (b : Bell) q,
    sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q →
    ∀ (pend : Noun) r, compiledNary AP (wsccs st q.2) b q.1 = some r →
      nock (C naryFol (C (C b.toNoun (FinMap.setNoun q.1)) (C corB6 (C (stNoun (wsccs st q.2) pend) corLib))))
        naryFol = some (C (Straight.toNoun r.1) (cacheNoun r.2))

/-- **(G7) THE LINK OF `+optimize`** (arm 2941 of `optK`; owner: track FAST for the equation of k23's glue to
`optArm passesH`), on the straight that `+compiled-mono` / `+compiled-nary` returned at a state with the two invariants (`InvXN`
gives `OptOK`, so `Opt.NoLti`, of a straight found in `nary.cache`). -/
def OptL : Prop :=
  ∀ (st : SX), InvXW (M := FinMap) (H := Unit) libP RGN st → InvXN (M := FinMap) (H := Unit) libP RGN st → ∀ (b : Bell) q,
    sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q →
    ∀ (m : Bool) r, (if m then compiledMono AP (wsccs st q.2) b q.1 else compiledNary AP (wsccs st q.2) b q.1) = some r →
    ∀ out, optArm passesH r.1 = some out →
      nock (C optFol (C (Straight.toNoun r.1) optK)) optFol = some (Straight.toNoun out)

/-! ## The compile step, `%dire`, `%full` at the pill's core -/

attribute [local irreducible] corB2 corB6 corLib optK drvK ana layer2 monoA naryA sccA optA skaA gateDireF gateFullF
  gateJetTest

/-- **The three callees of the compile step** (`+scc-of`, `+compiled-mono` or `+compiled-nary`, `+optimize`) where
the model's step returns. -/
theorem step_core (m : Bool) (hC : bif m then MonoL else NaryL) (hO : OptL) {st : SX}
    (hW : InvXW (M := FinMap) (H := Unit) libP RGN st) (hI : InvXN (M := FinMap) (H := Unit) libP RGN st) {b : Bell} {p : Straight TM × SX}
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
  | true => exact hC st hW hI b q hq' pend r hr
  | false => exact hC st hW hI b q hq' pend r hr

/-- **THE `%dire` BRANCH AT THE PILL'S CORE.** -/
theorem dire_core (hM : MonoL) (hN : NaryL) (hO : OptL) {s : SX}
    (hW : InvXW (M := FinMap) (H := Unit) libP RGN s) (hI : InvXN (M := FinMap) (H := Unit) libP RGN s) (b : Bell) (m : Bool) {p : Straight TM × SX}
    (h : compileStepF AP (optArm passesH) s b m = some p) (pend gb ovo : Noun) :
    nock (C (Ovum.toNoun (Ovum.dire b m)) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateDireF =
      some (C (Prod.toNoun (Prod.ir b p.1 (A 0))) (coreNoun corB2 corB6 corLib p.2 pend)) := by
  obtain ⟨q, r, e, h1, h2, h3⟩ := step_core m (by cases m <;> assumption) hO hW hI h pend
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

/-- **THE `%full` BRANCH AT THE PILL'S CORE**, past the scan: `+ska-poke`, the test of the jetted root (no: `jets-hot`
is empty), the compile step by subject. -/
theorem full_core (hS : SkaPokeL) (hM : MonoL) (hO : OptL) {s : SX} {pend : Noun} (hpend : JugOK pend) (hok : OkX s)
    (hP : InvP s) (sub f₁ f₂ : Noun) {q : Bell × LongB FinMap × JX FinMap Total.Regs × Noun}
    (hq : AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q)
    (hW1 : InvXW (M := FinMap) (H := Unit) libP RGN ({ s with long := q.2.1, jets := q.2.2.1 } : SX))
    (hI1 : InvXN (M := FinMap) (H := Unit) libP RGN ({ s with long := q.2.1, jets := q.2.2.1 } : SX))
    {p : Straight TM × SX}
    (h : compileStepF AP (optArm passesH) ({ s with long := q.2.1, jets := q.2.2.1 } : SX) q.1 true = some p)
    (gb ovo : Noun) :
    nock (C (Ovum.toNoun (Ovum.full sub (C f₁ f₂))) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateFullF =
      some (C (Prod.toNoun (Prod.ir q.1 p.1 q.2.2.2)) (coreNoun corB2 corB6 corLib p.2
        (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2)))))) := by
  obtain ⟨q', r, e, h1, h2, h3⟩ := step_core true hM hO hW1 hI1 h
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

/-! ## The `%fast` branch, and the link at the pill's core -/

/-- **(G8, G9, G10) THE `%fast` BRANCH AT THE PILL'S CORE** (owner: track FAST): where the model's `%fast` branch
returns, the Nock of the branch `gateFastF` (`FastC.fsB`) returns `[~ ..poke]` with the model's new `jets` and
cache, and `pend.jets` as `Jug.pendNext` has it.  The walk of the branch from its callees is
`Gate.gateFast_run`, `Gate.fsRoll_some`, `Gate.gateFastU_keep`, `Gate.gateFastU_reset`. -/
def FastL : Prop :=
  ∀ (s : SX) (pend : Noun), JugOK pend → OkX s → InvP s → ∀ (rs : Bool) (p : Noun) q, fastPokeN s rs p = some q →
    ∀ (gb ovo : Noun),
      nock (C (Ovum.toNoun (Ovum.fast rs p)) (C gb (C ovo (coreNoun corB2 corB6 corLib s pend)))) gateFastF =
        some (C (A 0) (coreNoun corB2 corB6 corLib ({ s with jets := q.1, cache := q.2 } : SX)
          (pendNext pend s.jets.reg.core q.1.reg.core (Ovum.fast rs p) (Prod.nil : Prod TM))))

/-- **THE LINK OF `+poke` AT THE PILL'S CORE**: the text of `Top.PokeLink` with the context fixed to the core
`[corB2 corB6 state corLib]` (no `den` hypothesis).  `Top.PokeLink` is for every context that fits the knowledge of
the bell, which is masked (`K.any`) at every core the callees live in, so no callee link applies there
(`S/gate/FINDING-MASK.md`); the top reads the link at this core only (`Top.link_in_dom`). -/
def PokeLinkCore : Prop :=
  ∀ (lib : Lib) (s : SX) (pend ovo : Noun) (hpend : JugOK pend) (hok : OkX s) (hI : InvP s),
    ∀ r, pokeArm s pend ovo = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C Gen.Entry.fol0 (C ovo (coreNoun corB2 corB6 corLib s pend))) Gen.Entry.fol0 =
        some (Tone.zero (C r.1.toNoun (coreNoun corB2 corB6 corLib r.2.1 r.2.2)))

/-- `Top.PokeLink` gives the link at the pill's core. -/
theorem pokeLinkCore_of_link (hL : PokeLink) : PokeLinkCore := fun lib s pend ovo hpend hok hI r hr gul tr =>
  hL lib (den_core (stNoun s pend)) s pend ovo rfl hpend hok hI r hr gul tr _ rfl

/-- **`PokeLinkCore` FROM THE LINKS OF THE CALLEES.**  The gate `s2/poke/$` walked (`GateNock.lean`):
`+validate-ovum`, `+scc-of`, the library calls and the test of the jetted root are paid here; what is left is
one statement per callee that has no closed link: `+ska-poke` (ANA), `+compiled-mono`, `+compiled-nary` (DRV),
`+optimize` (FAST for the model equation), and the `%fast` branch (FAST). -/
theorem pokeLinkCore_of (hS : SkaPokeL) (hM : MonoL) (hN : NaryL) (hO : OptL) (hF : FastL) : PokeLinkCore := by
  intro lib s pend ovo hpend hok hI r hr gul tr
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
      exact (gate_switch_full _ _).trans (full_core hS hM hO hpend hok hI sub f₁ f₂ hq hW1 hN1 hp1 _ _)
  | dire b m =>
    have hp' : pokeSF AP (optArm passesH) s (Ovum.dire b m) = some (pr, s') := hp
    simp only [pokeSF] at hp'
    obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp'
    cases hp2
    exact (gate_switch_dire _ _).trans (dire_core hM hN hO hW0 hN0 b m hp1 pend _ _)
  | fast rs p =>
    rw [pokeP_fast] at hp
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hp
    cases e
    exact (gate_switch_fast _ _).trans (hF s pend hpend hok hI rs p q hq _ _)
  | jets p =>
    have hn : pokeP s (Ovum.jets p) = none := rfl
    rw [hn] at hp
    cases hp

end Formalization.Link.Gate

#print axioms Formalization.Link.Gate.key_empty
#print axioms Formalization.Link.Gate.has_empty
#print axioms Formalization.Link.Gate.validate_core
#print axioms Formalization.Link.Gate.sccOf_core
#print axioms Formalization.Link.Gate.step_core
#print axioms Formalization.Link.Gate.dire_core
#print axioms Formalization.Link.Gate.full_core
#print axioms Formalization.Link.Gate.pokeLinkCore_of_link
#print axioms Formalization.Link.Gate.pokeLinkCore_of
