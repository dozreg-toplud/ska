import proofs.Link.Poke.Out
import proofs.Link.Poke.Roll
import proofs.Link.Poke.Jugs
import proofs.Link.Poke.Restore
import proofs.Link.Poke.GateLink

/-!
# `FastBranchLink`: the `%fast` branch of the gate of `+poke` at the pill's core

`fastBranchLink : FastBranchLink`, with NO hypothesis: where the model's `%fast` branch `Total.fastPokeN` returns, the Nock of
the branch (`Gate.gateFastF`) at the pill's core `[corB2 corB6 state corLib]` returns `[~ core']`, the core of the
model's new state at `Jug.pendNext`.

The walk of the branch is in `GateNock.lean` and `GateLink.lean` (`Gate.gateFast_run`, `Gate.fsRoll_some`, `Gate.gateFastU_keep`,
`Gate.gateFastU_reset`, `Gate.key_empty`); the links of its callees are in `Roll.lean`, `Jugs.lean`, `Restore.lean` and `Out.lean` of this directory:

* the roll: `Fast.fold_some0` (the fold of the step gate's Nock is the model's `fastRoll`), `Fast.fsBunt_some`
  (the bunt of the step gate's sample);
* no reset: `Fast.djOuter`, `Fast.ujOuter`, `Fast.pend_fast` (`+dif-ju`, `+uni-ju` at `Jug.pendNext`);
* a reset: `Fast.coleRestore_link` (`+ska-cole-restore` at the model's `coleUpdate`), `Fast.cole_test`,
  `Fast.cacheNoun_drop` (the test of the caches).

The side conditions come from the type of the registrations (`Total.jugOK_toNoun`) and from the antecedent
`JugOK pend` of the statement.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Fast

open Nock Pill Hoon SkaModel Formalization.SkaModel.Total Formalization.Compiler
open Formalization.Compiler.FastC Formalization.Compiler.FastM
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Comp Formalization.SkaModel.Raw
open Formalization.SkaModel.Frame Formalization.SkaModel.Top Formalization.SkaModel.Jug
open Formalization.Link.State
open Formalization.SkaModel.Glue (libP)

/-- The noun of a `%fast` ovum. -/
theorem fast_toNoun (rs : Bool) (p : Noun) : (Ovum.fast rs p).toNoun = C (A 1953718630) (C (flag rs) p) := rfl

/-- The pill's core by GATE's parts. -/
theorem coreNoun_parts (s : SX) (pend : Noun) :
    coreNoun corB2 corB6 corLib s pend =
      Gate.gCtx corB2 corB6 (Gate.gSt (C (Gate.gJets s.jets.reg.root.jugNoun s.jets.reg.core.jugNoun s.jets.reg.batt.jugNoun
        s.jets.reg.arms.jugNoun pend (FinMap.toNoun Ring.toNoun s.jets.cole) (backNoun s.jets.cole))
          (lrestNoun s.long)) (A 0) (cacheNoun s.cache)) corLib := rfl

/-- The noun of a cache by GATE's parts. -/
theorem cacheNoun_parts (c : PokeM.Cache FinMap RawStGenCheck.TM (CRX FinMap)) :
    cacheNoun c = Gate.gCache (FinMap.toNoun Straight.toNoun c.nary) (FinMap.toNoun Straight.toNoun c.mono)
      (FinMap.toNoun FinMap.setNoun c.sccs) (FinMap.toNoun Nomm.toNoun c.rest.inl)
      (FinMap.toNoun NeedOrd.toNoun c.rest.sure) (FinMap.toNoun FinMap.setNoun c.rest.live)
      (FinMap.toNoun NeedOrd.toNoun c.rest.shapes) := rfl

/-- **The roll of the branch at the pill's core** returns the noun of the registrations of the model's roll. -/
theorem roll_core (s : SX) (pend : Noun) (rs : Bool) (l : List Noun) (gb ovo : Noun) {reg' : Regs}
    (hr : fastRoll (listN l) (fastReg0 s rs) = some reg') :
    nock (C (reg0N rs s.jets.reg.root.jugNoun s.jets.reg.core.jugNoun s.jets.reg.batt.jugNoun s.jets.reg.arms.jugNoun)
      (C s.jets.reg.core.jugNoun (C (C (A 1953718630) (C (flag rs) (listN l))) (C gb (C ovo
        (coreNoun corB2 corB6 corLib s pend)))))) fsRoll = some reg'.toNoun := by
  refine Gate.fsRoll_some _ _ l (e := C (A 0) (C (A 1) (A 0))) ?_ ?_ ?_ ?_ (fold_some0 s rs l reg' hr)
  · simp [coreNoun, nock_exec]
  · simp [coreNoun, nock_exec]
  · simp [nock_exec]
  · have hK : slot? 511 corLib = some k11 := by kernel_rfl
    refine fsBunt_some _ _ ?_ ?_ ?_
    · simp [coreNoun, nock_exec]
    · generalize corLib = L at hK
      simp [coreNoun, nock_exec, hK]
    · simp [nock_exec]

/-- **(G8, G9, G10) THE `%fast` BRANCH AT THE PILL'S CORE.** -/
theorem _root_.Formalization.Link.fastBranchLink : FastBranchLink := by
  intro s pend hpend hok rs p q hq gb ovo
  obtain ⟨reg', hr, hcase⟩ := fastPokeN_some hq
  obtain ⟨l, rfl⟩ := roll_list hr
  have hroll := roll_core s pend rs l gb ovo hr
  rw [fast_toNoun]
  rw [coreNoun_parts] at hroll ⊢
  refine Gate.gateFast_run rs (listN l) gb ovo corB2 corB6 _ _ _ _ pend _ _ _ (A 0) _ corLib hroll ?_
  obtain ⟨root', core', batt', arms', new'⟩ := reg'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, cole, hc, rfl⟩
  · -- no reset: `+dif-ju`, `+uni-ju`
    obtain ⟨DIF, hd, hu⟩ := pend_fast pend s.jets.reg.core.jugNoun core'.jugNoun hpend (jugOK_toNoun _)
      (jugOK_toNoun _) (listN l) (Prod.nil : Prod RawStGenCheck.TM)
    have hd2 : nock ana djArm = some (C djFol (C (A 0) ana)) := by rw [djArm_eq]; exact gateArmS_run _ _ _
    have hu2 : nock ana ujArm = some (C ujFol (C (A 0) ana)) := by rw [ujArm_eq]; exact gateArmS_run _ _ _
    rw [cacheNoun_parts]
    exact Gate.gateFastU_keep Gate.lib_ana root'.jugNoun core'.jugNoun batt'.jugNoun arms'.jugNoun
      (listNoun newNoun new') s.jets.reg.core.jugNoun (listN l) gb ovo corB2 corB6
      _ _ _ _ pend _ _ _ (A 0) _ _ _ _ _ _ _
      ana_djArm hd2 (djOuter core'.jugNoun ana) hd ana_ujArm hu2 (ujOuter pend ana) hu
  · -- a reset: `+ska-cole-restore`, the test of the caches
    have hcr := coleRestore_link s pend ⟨root', core', batt', arms', new'⟩ cole hc
    have hc2 : nock ana crArm = some (C crFol (C crSam ana)) := by rw [crArm_eq]; exact gateArmS_run _ _ _
    rw [cacheNoun_parts]
    have h := Gate.gateFastU_reset Gate.lib_layer2 Gate.lib_ana root'.jugNoun core'.jugNoun batt'.jugNoun
      arms'.jugNoun (listNoun newNoun new') s.jets.reg.core.jugNoun (listN l)
      gb ovo corB2 corB6 s.jets.reg.root.jugNoun s.jets.reg.core.jugNoun s.jets.reg.batt.jugNoun s.jets.reg.arms.jugNoun pend
      (FinMap.toNoun Ring.toNoun s.jets.cole) (backNoun s.jets.cole) (lrestNoun s.long) (A 0)
      (FinMap.toNoun Straight.toNoun s.cache.nary) (FinMap.toNoun Straight.toNoun s.cache.mono)
      (FinMap.toNoun FinMap.setNoun s.cache.sccs) (FinMap.toNoun Nomm.toNoun s.cache.rest.inl)
      (FinMap.toNoun NeedOrd.toNoun s.cache.rest.sure) (FinMap.toNoun FinMap.setNoun s.cache.rest.live)
      (FinMap.toNoun NeedOrd.toNoun s.cache.rest.shapes)
      (k1 := root'.jugNoun) (k2 := core'.jugNoun) (k3 := batt'.jugNoun) (k4 := arms'.jugNoun) (k5 := A 0)
      (callN' := FinMap.toNoun Ring.toNoun cole) (backN' := backNoun cole)
      (lrest' := lrestNoun s.long)
      Gate.key_empty ana_crArm hc2 hcr
    refine Eq.trans h ?_
    by_cases ht : Treap.tap cole = Treap.tap s.jets.cole
    · have hn : FinMap.toNoun Ring.toNoun s.jets.cole = FinMap.toNoun Ring.toNoun cole :=
        ((cole_test cole s.jets.cole).mpr ht).symm
      rw [ite_eq_left hn]
      simp only [ite_eq_left ht]
      rfl
    · have hn : ¬ FinMap.toNoun Ring.toNoun s.jets.cole = FinMap.toNoun Ring.toNoun cole :=
        fun e => ht ((cole_test cole s.jets.cole).mp e.symm)
      rw [ite_eq_right hn]
      simp only [ite_eq_right ht]
      have hdrop := cacheNoun_drop s.cache
      show _ = some (C (A 0) (Gate.gCtx corB2 corB6 (Gate.gSt (C (Gate.gJets root'.jugNoun core'.jugNoun batt'.jugNoun arms'.jugNoun (A 0)
        (FinMap.toNoun Ring.toNoun cole) (backNoun cole)) (lrestNoun s.long)) (A 0)
        (cacheNoun (dropCache s.cache))) corLib))
      rw [hdrop]
      rfl

end Fast
end Link
end Formalization
