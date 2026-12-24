import lemmas.Link.Drv.RoadPure
import lemmas.Link.Drv.RootArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `road-pure` in the `minkR` form, and `+compile-scc` (track DRV, run three; level 5)

```hoon
++  compile-scc
  ~%  %compile-scc  ..ride  ~
  |=  [scc=(set bell) long-ska=.. jets-hot=jets-comp cache=comp-cache]
  ^-  [(map bell straight) cache=comp-cache]
  =*  args  +<
  (road-pure |.((compile-scc-in args)))
```

`road-pure` runs its trap under `+mule:vi` (`+mink` with no scry gate) and then once more directly.  Its link in
the `nock` form is old (`rp_run_iff`, `lemmas/Compiler/RoadPure.lean`: the gate returns `y` exactly when `+mink` of
the trap ends in `%0` and the direct run returns `y`); the pill's formula of `road-pure` is still `rpBat` (read
off the dump of the current pill, 2026-12-23: the bell that `s6/compile-scc/$` calls).

**The `minkR` form** (`roadPure_minkR`): a trap that returns `y` under `minkR` with NO scry gate returns `y` as
plain Nock (`nock_of_minkR`), so `+mink` of it ends in `%0` (`mink_of_evalH`) and `road-pure` returns `y` as plain
Nock; a product of plain Nock is a `%0` of `minkR` from any trace and with any scry gate (`minkR_of_nock`).  So the
link of a trap's body, which the scripts and the closing induction state for every scry gate and trace, passes
through `road-pure` whole.

**`+compile-scc`** (`compileScc_minkR`): the formula `cscFol` of the gate (read off the dump: bell
`s6/compile-scc/$`), on the gate's core `[cscFol sam ctx]`: `road-pure` is the gate at axis 510 of the context,
the trap is `[cscTrapBat core]`, and the trap pulls `+compile-scc-in` (arm 1364 of the context) and slams it on
the sample.  The context enters by plain facts (slots and the arm's product), so the theorem holds at any context
that has them; at the pill's core they are kernel facts.

**`compileScc_arm`**: with `closingX_arm` (`RootArm.lean`), the Nock of `+compile-scc` returns the product of the
model's arm `sccArmX`, under `BodyLink` at `Q := StepQ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-- **`road-pure` in the `minkR` form.**  In a context with `layer4` at 63 and `+mean` at arm 2558 of the core at
31: where the trap, kicked, returns `y` under `minkR` with no scry gate, the gate returns `y` under `minkR` from
any trace and with any scry gate. -/
theorem roadPure_minkR (lib : Lib) {T ctx L5 y : Noun} (hl4 : slot? 63 ctx = some layer4)
    (hl5 : slot? 31 ctx = some L5) (hmean : slot? 2558 L5 = some rpMeanArm)
    (h : minkR lib (A 0) [] T rpK = some (Tone.zero y)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C rpBat (C T ctx)) rpBat = some (Tone.zero y) := by
  have hn : nock T rpK = some y := nock_of_minkR h
  apply minkR_of_nock lib gul tr
  rw [rp_run_iff T ctx L5 y hl4 hl5 hmean]
  obtain ⟨n, hm⟩ := mink_of_evalH rpLib (A 0) (SkaModel.Eval.toEvalH (eval_of_nock hn))
  exact ⟨⟨y, n, hm []⟩, hn⟩

/-- The battery of the trap of `+compile-scc`: `[8 [9 1364 0 15] 9 2 10 [6 0 30] 0 2]`
(`(compile-scc-in args)`). -/
def cscTrapBat : Noun :=
  C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 15))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))

/-- The formula of the gate `+compile-scc`:
`[7 [0 1] 8 [0 2046] 9 2 10 [6 7 [0 3] [1 cscTrapBat] 0 1] 0 2]`. -/
def cscFol : Noun :=
  C (A 7) (C (C (A 0) (A 1))
    (C (A 8) (C (C (A 0) (A 2046))
      (C (A 9) (C (A 2) (C (A 10)
        (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) cscTrapBat) (C (A 0) (A 1))))))
          (C (A 0) (A 2)))))))))

/-- The trap of `+compile-scc`, kicked, is `+compile-scc-in` slammed on the sample. -/
theorem cscTrap_nock {fol sam ctx af fin bunt : Noun} (harm : slot? 1364 ctx = some af)
    (hgate : nock ctx af = some (C fin (C bunt ctx))) :
    nock (C cscTrapBat (C fol (C sam ctx))) rpK = nock (C fin (C sam ctx)) fin := by
  unfold rpK cscTrapBat
  simp [nock_exec, harm, hgate]

/-- The gate `+compile-scc` is `road-pure` slammed on its trap. -/
theorem cscGate_nock {sam ctx rpS rpC : Noun} (hrp : slot? 510 ctx = some (C rpBat (C rpS rpC))) :
    nock (C cscFol (C sam ctx)) cscFol =
      nock (C rpBat (C (C cscTrapBat (C cscFol (C sam ctx))) rpC)) rpBat := by
  conv => lhs; arg 2; unfold cscFol
  generalize cscFol = F
  generalize rpBat = RB at hrp ⊢
  simp [nock_exec, hrp]

/-- **`+compile-scc` in the `minkR` form**: where `+compile-scc-in` on the same sample and context returns `y`
(with no scry gate), the gate `+compile-scc` returns `y`, from any trace and with any scry gate. -/
theorem compileScc_minkR (lib : Lib) {sam ctx rpS rpC L5 af fin bunt y : Noun}
    (hrp : slot? 510 ctx = some (C rpBat (C rpS rpC))) (hl4 : slot? 63 rpC = some layer4)
    (hl5 : slot? 31 rpC = some L5) (hmean : slot? 2558 L5 = some rpMeanArm)
    (harm : slot? 1364 ctx = some af) (hgate : nock ctx af = some (C fin (C bunt ctx)))
    (hin : minkR lib (A 0) [] (C fin (C sam ctx)) fin = some (Tone.zero y)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C cscFol (C sam ctx)) cscFol = some (Tone.zero y) := by
  have hn : nock (C fin (C sam ctx)) fin = some y := nock_of_minkR hin
  have ht : minkR lib (A 0) [] (C cscTrapBat (C cscFol (C sam ctx))) rpK = some (Tone.zero y) :=
    minkR_of_nock lib (A 0) [] ((cscTrap_nock harm hgate).trans hn)
  have hr := roadPure_minkR lib hl4 hl5 hmean ht (A 0) []
  exact minkR_of_nock lib gul tr ((cscGate_nock hrp).trans (nock_of_minkR hr))

/-- **The Nock of `+compile-scc` returns the product of the model's arm `sccArmX`**, under `BodyLink` at
`Q := StepQ` (`closingX_arm`).  The context `outC` of the core of `+compile-scc` and `+compile-scc-in` enters by
the facts of `closingX_arm` and of `compileScc_minkR`. -/
theorem compileScc_arm {R H : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func : Bell} {fC : UnaFuel FinMap R} {h : H}
    {u : FinMap Bell (Straight TM) × CacheX} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hh : (tapKeys scc).head? = some func)
    (hu : sccArmX sccFuelX fC scc L j h c = some u)
    (hkey : Treap.get c.sccs func = some scc)
    {callsN outC lsN jhN rpS rpC L5 af bunt : Noun}
    (hDso : den st scc_of_hit_ctxK outC) (hDin : den st compile_scc_in_hit_ctxK outC)
    (hl2o : slot? 65535 outC = some layer2)
    (hrp : slot? 510 outC = some (C rpBat (C rpS rpC))) (hl4 : slot? 63 rpC = some layer4)
    (hl5 : slot? 31 rpC = some L5) (hmean : slot? 2558 L5 = some rpMeanArm)
    (harm : slot? 1364 outC = some af)
    (hgate : nock outC af = some (C (st.env «s6/compile-scc-in/$».row.f) (C bunt outC)))
    (HBody : ∀ U, B1Ctx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheOf c) U func → CacheLe [] (cacheOf c) U →
      BodyLink (coX c.sccs) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheOf c) U
        func (InlJ (tabX sccFuelX L j c.sccs scc c.rest.inl) c.sccs)
        (NSccX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (st.env «s6/compile-scc-in/$».row.f) lsN jhN outC c.sccs)
        (NLeafX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (st.env «s6/comp/$/callee-compiled/$».row.f)
          (den st callee_compiled_ctxK) callsN outC lsN jhN c.sccs)) :
    ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C cscFol (C (C (FinMap.setNoun scc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) cscFol =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun u.1) (Frame.cacheNoun u.2))) := fun gul tr =>
  compileScc_minkR lib hrp hl4 hl5 hmean harm hgate
    (closingX_arm hI hcov hin hS hscc hinl hw hd hh hu hkey hDso hDin hl2o HBody (A 0) []) gul tr

/-! ## At the pill's core

The core in which `+compile-scc` and `+compile-scc-in` are arms (`..ride`): the battery `s6` on the core of the
library's types.  The facts that `compileScc_arm` asks of the context are kernel facts there, and `cscFol` is the
body of the pill's arm `+compile-scc` (`drvCsc_shape`); the two `den` facts of the table hold there by `den_fit`
(`drvK_dso_den`, `drvK_din_den`). -/

/-- The core of the driver's arms: the battery `s6` on the core of the types (`s7` on `[0 ana]`). -/
def drvK : Noun := C armtab.«s6».bat (C armtab.«s7».bat (C (A 0) ana))

theorem drvK_rp : slot? 510 drvK = some (C rpBat (C rpSam rpCtx)) := by kernel_rfl

theorem drvK_l2 : slot? 65535 drvK = some layer2 := by kernel_rfl

theorem drvK_csi : slot? 1364 drvK = some armtab.«s6/compile-scc-in».arm := by kernel_rfl

theorem drvK_csc : slot? 6110 drvK = some armtab.«s6/compile-scc».arm := by kernel_rfl

/-- The sample bunt of `+compile-scc-in`, kept whole. -/
noncomputable def drvCsiBunt : Noun := (slot? 53 armtab.«s6/compile-scc-in».arm).getD (A 0)

/-- The clue of the `%fast` hint of `+compile-scc-in`, kept whole. -/
noncomputable def drvCsiClue : Noun := (slot? 123 armtab.«s6/compile-scc-in».arm).getD (A 0)

/-- The sample bunt of `+compile-scc`, kept whole. -/
noncomputable def drvCscBunt : Noun := (slot? 53 armtab.«s6/compile-scc».arm).getD (A 0)

/-- The clue of the `%fast` hint of `+compile-scc`, kept whole. -/
noncomputable def drvCscClue : Noun := (slot? 123 armtab.«s6/compile-scc».arm).getD (A 0)

/-- The arm `+compile-scc-in` of the pill: the gate of the table's formula, under its `%fast` hint. -/
theorem drvCsi_shape : armtab.«s6/compile-scc-in».arm =
    C (A 7) (C (C (A 8) (C (C (A 1) drvCsiBunt) (C (C (A 1) (st.env «s6/compile-scc-in/$».row.f)) (C (A 0) (A 1)))))
      (C (A 11) (C (C (A 0x74736166) (C (A 1) drvCsiClue)) (C (A 0) (A 1))))) := by
  rw [compile_scc_in_hit_fol]
  kernel_rfl

/-- **The arm `+compile-scc` of the pill is the gate of `cscFol`**, under its `%fast` hint. -/
theorem drvCsc_shape : armtab.«s6/compile-scc».arm =
    C (A 7) (C (C (A 8) (C (C (A 1) drvCscBunt) (C (C (A 1) cscFol) (C (A 0) (A 1)))))
      (C (A 11) (C (C (A 0x74736166) (C (A 1) drvCscClue)) (C (A 0) (A 1))))) := by kernel_rfl

/-- An arm that makes a gate under a `%fast` hint with a constant clue: `[body bunt core]`. -/
theorem gateArm_nock (U B CL d : Noun) :
    nock d (C (A 7) (C (C (A 8) (C (C (A 1) U) (C (C (A 1) B) (C (A 0) (A 1)))))
      (C (A 11) (C (C (A 0x74736166) (C (A 1) CL)) (C (A 0) (A 1)))))) = some (C B (C U d)) := by
  simp [nock_exec]

theorem drvK_csi_gate : nock drvK armtab.«s6/compile-scc-in».arm =
    some (C (st.env «s6/compile-scc-in/$».row.f) (C drvCsiBunt drvK)) := by
  rw [drvCsi_shape]
  exact gateArm_nock _ _ _ _

/-- The arm `+compile-scc`, pulled from the pill's core, is the gate `[cscFol bunt core]`. -/
theorem drvK_csc_gate : nock drvK armtab.«s6/compile-scc».arm = some (C cscFol (C drvCscBunt drvK)) := by
  rw [drvCsc_shape]
  exact gateArm_nock _ _ _ _

set_option maxRecDepth 100000 in
/-- The pill's core fits what the bell of `+scc-of` knows of its context (`den_fit`: every literal one kernel
evaluation). -/
theorem drvK_dso_den : den st scc_of_hit_ctxK drvK := by unfold drvK; den_fit

set_option maxRecDepth 100000 in
/-- The pill's core fits what the bell of `+compile-scc-in` knows of its context. -/
theorem drvK_din_den : den st compile_scc_in_hit_ctxK drvK := by unfold drvK; den_fit

/-- **`+compile-scc` of the pill returns the product of the model's arm `sccArmX`**: `compileScc_arm` at the
pill's core `drvK`, the slots, the arm and the two `den` facts of the context discharged (`drvK_dso_den`,
`drvK_din_den`).  Left on the Nock's side: `BodyLink` at `Q := StepQ`. -/
theorem compileScc_pill {R H : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func : Bell} {fC : UnaFuel FinMap R} {h : H}
    {u : FinMap Bell (Straight TM) × CacheX} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hh : (tapKeys scc).head? = some func)
    (hu : sccArmX sccFuelX fC scc L j h c = some u)
    (hkey : Treap.get c.sccs func = some scc)
    {callsN lsN jhN : Noun}
    (HBody : ∀ U, B1Ctx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheOf c) U func → CacheLe [] (cacheOf c) U →
      BodyLink (coX c.sccs) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheOf c) U
        func (InlJ (tabX sccFuelX L j c.sccs scc c.rest.inl) c.sccs)
        (NSccX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (st.env «s6/compile-scc-in/$».row.f) lsN jhN drvK c.sccs)
        (NLeafX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (st.env «s6/comp/$/callee-compiled/$».row.f)
          (den st callee_compiled_ctxK) callsN drvK lsN jhN c.sccs)) :
    ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C cscFol (C (C (FinMap.setNoun scc) (C lsN (C jhN (Frame.cacheNoun c)))) drvK)) cscFol =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun u.1) (Frame.cacheNoun u.2))) :=
  compileScc_arm hI hcov hin hS hscc hinl hw hd hh hu hkey drvK_dso_den drvK_din_den drvK_l2 drvK_rp rp_l4 rp_l5 rp_mean_at
    drvK_csi drvK_csi_gate HBody

end Formalization.Link

#print axioms Formalization.Link.roadPure_minkR
#print axioms Formalization.Link.compileScc_minkR
#print axioms Formalization.Link.compileScc_arm
#print axioms Formalization.Link.drvCsc_shape
#print axioms Formalization.Link.drvK_csc_gate
#print axioms Formalization.Link.drvK_dso_den
#print axioms Formalization.Link.drvK_din_den
#print axioms Formalization.Link.compileScc_pill
