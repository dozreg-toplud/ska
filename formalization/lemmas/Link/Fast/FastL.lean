import lemmas.Link.Fast.Out
import lemmas.Link.Fast.Roll
import lemmas.Link.Fast.Jugs
import lemmas.Link.Fast.Restore
import lemmas.Link.Gate.GateLink

/-!
# `Gate.FastL`: the `%fast` branch of the gate of `+poke` at the pill's core (track FAST)

`fastL : Gate.FastL`, with NO hypothesis: where the model's `%fast` branch `Total.fastPokeN` returns, the Nock of
the branch (`Gate.gateFastF`) at the pill's core `[corB2 corB6 state corLib]` returns `[~ core']`, the core of the
model's new state at `Jug.pendNext`.

The walk of the branch is track GATE's (`Gate.gateFast_run`, `Gate.fsRoll_some`, `Gate.gateFastU_keep`,
`Gate.gateFastU_reset`, `Gate.key_empty`); its callees are this track's:

* the roll: `Fast.fold_some0` (the fold of the step gate's Nock is the model's `fastRoll`), `Fast.fsBunt_some`
  (the bunt of the step gate's sample);
* no reset: `Fast.djOuter`, `Fast.ujOuter`, `Fast.pend_fast` (`+dif-ju`, `+uni-ju` at `Jug.pendNext`);
* a reset: `Fast.coleRestore_link` (`+ska-cole-restore` at the model's `coleUpdate`), `Fast.cole_test`,
  `Fast.cacheNoun_drop` (the test of the caches).

The side conditions are paid from `InvP s` (`Fast.rgn_roll`, `Fast.jugOK_core0`, `Fast.jugOK_core'`) and the
premise `JugOK pend` of the statement.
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

/-- The library of the section is the pill's, in this file only. -/
local instance libAtFL : LibAt libP := ⟨⟩

/-- The noun of a `%fast` ovum. -/
theorem fast_toNoun (rs : Bool) (p : Noun) : (Ovum.fast rs p).toNoun = C (A 1953718630) (C (flag rs) p) := rfl

/-- The pill's core by GATE's parts. -/
theorem coreNoun_parts (s : SX) (pend : Noun) :
    coreNoun corB2 corB6 corLib s pend =
      Gate.gCtx corB2 corB6 (Gate.gSt (C (Gate.gJets s.jets.reg.root s.jets.reg.core s.jets.reg.batt
        s.jets.reg.arms pend (FinMap.toNoun (fun x => x) s.jets.cole) (backNoun s.jets.cole))
          (lrestNoun s.long s.jets.flags)) (A 0) (cacheNoun s.cache)) corLib := rfl

/-- The noun of a cache by GATE's parts. -/
theorem cacheNoun_parts (c : PokeM.Cache FinMap RawStGenCheck.TM (CRX FinMap)) :
    cacheNoun c = Gate.gCache (FinMap.toNoun Straight.toNoun c.nary) (FinMap.toNoun Straight.toNoun c.mono)
      (FinMap.toNoun FinMap.setNoun c.sccs) (FinMap.toNoun Nomm.toNoun c.rest.inl)
      (FinMap.toNoun NeedOrd.toNoun c.rest.sure) := rfl

/-- **The roll of the branch at the pill's core** returns the noun of the registrations of the model's roll. -/
theorem roll_core (s : SX) (pend : Noun) (rs : Bool) (l : List Noun) (gb ovo : Noun) {reg' : Regs}
    (hr : fastRoll (listN l) (fastReg0 s rs) = some reg') :
    nock (C (reg0N rs s.jets.reg.root s.jets.reg.core s.jets.reg.batt s.jets.reg.arms)
      (C s.jets.reg.core (C (C (A 1953718630) (C (flag rs) (listN l))) (C gb (C ovo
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
theorem fastL : Gate.FastL := by
  intro s pend hpend hok hI rs p q hq gb ovo
  obtain ⟨reg', hr, hcase⟩ := fastPokeN_some hq
  obtain ⟨l, rfl⟩ := roll_list hr
  have hroll := roll_core s pend rs l gb ovo hr
  rw [fast_toNoun]
  rw [coreNoun_parts] at hroll ⊢
  refine Gate.gateFast_run rs (listN l) gb ovo corB2 corB6 _ _ _ _ pend _ _ _ (A 0) _ corLib hroll ?_
  obtain ⟨root', core', batt', arms', new'⟩ := reg'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, cole, hc, rfl⟩
  · -- no reset: `+dif-ju`, `+uni-ju`
    obtain ⟨DIF, hd, hu⟩ := pend_fast pend s.jets.reg.core core' hpend (jugOK_core0 hI)
      (jugOK_core' hI false hr) (listN l) (Prod.nil : Prod RawStGenCheck.TM)
    have hd2 : nock ana djArm = some (C djFol (C (A 0) ana)) := by rw [djArm_eq]; exact gateArmS_run _ _ _
    have hu2 : nock ana ujArm = some (C ujFol (C (A 0) ana)) := by rw [ujArm_eq]; exact gateArmS_run _ _ _
    rw [cacheNoun_parts]
    exact Gate.gateFastU_keep Gate.lib_ana root' core' batt' arms' new' s.jets.reg.core (listN l) gb ovo corB2 corB6
      _ _ _ _ pend _ _ _ (A 0) _ _ _ _ _
      ana_djArm hd2 (djOuter core' ana) hd ana_ujArm hu2 (ujOuter pend ana) hu
  · -- a reset: `+ska-cole-restore`, the test of the caches
    have hR : RGN (⟨root', core', batt', arms', new'⟩ : Regs) := rgn_roll hI true hr
    have hcr := coleRestore_link s pend ⟨root', core', batt', arms', new'⟩ cole hR hc
    have hc2 : nock ana crArm = some (C crFol (C crSam ana)) := by rw [crArm_eq]; exact gateArmS_run _ _ _
    rw [cacheNoun_parts]
    have h := Gate.gateFastU_reset Gate.lib_l2 Gate.lib_ana root' core' batt' arms' new' s.jets.reg.core (listN l)
      gb ovo corB2 corB6 s.jets.reg.root s.jets.reg.core s.jets.reg.batt s.jets.reg.arms pend
      (FinMap.toNoun (fun x => x) s.jets.cole) (backNoun s.jets.cole) (lrestNoun s.long s.jets.flags) (A 0)
      (FinMap.toNoun Straight.toNoun s.cache.nary) (FinMap.toNoun Straight.toNoun s.cache.mono)
      (FinMap.toNoun FinMap.setNoun s.cache.sccs) (FinMap.toNoun Nomm.toNoun s.cache.rest.inl)
      (FinMap.toNoun NeedOrd.toNoun s.cache.rest.sure)
      (k1 := root') (k2 := core') (k3 := batt') (k4 := arms') (k5 := A 0)
      (callN' := FinMap.toNoun (fun x => x) cole) (backN' := backNoun cole)
      (lrest' := lrestNoun s.long s.jets.flags)
      Gate.key_empty ana_crArm hc2 hcr
    refine Eq.trans h ?_
    by_cases ht : Treap.tap cole = Treap.tap s.jets.cole
    · have hn : FinMap.toNoun (fun x => x) s.jets.cole = FinMap.toNoun (fun x => x) cole :=
        ((cole_test cole s.jets.cole).mpr ht).symm
      rw [if_pos hn]
      simp only [if_pos ht]
      rfl
    · have hn : ¬ FinMap.toNoun (fun x => x) s.jets.cole = FinMap.toNoun (fun x => x) cole :=
        fun e => ht ((cole_test cole s.jets.cole).mp e.symm)
      rw [if_neg hn]
      simp only [if_neg ht]
      have hdrop := cacheNoun_drop s.cache
      show _ = some (C (A 0) (Gate.gCtx corB2 corB6 (Gate.gSt (C (Gate.gJets root' core' batt' arms' (A 0)
        (FinMap.toNoun (fun x => x) cole) (backNoun cole)) (lrestNoun s.long s.jets.flags)) (A 0)
        (cacheNoun (dropCache s.cache))) corLib))
      rw [hdrop]
      rfl

end Fast
end Link
end Formalization

#print axioms Formalization.Link.Fast.roll_core
#print axioms Formalization.Link.Fast.fastL
