import lemmas.Total.SoftStepCall
import lemmas.Total.SoftStepCases

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step with tries of a call and of a tail call is a theorem (track TOT, run twenty-four, task 1)

`softStepTries01 : SoftStepTries01`: one `softEmit` of an open call of kind 0 (`%call`) or 1 (`%tail`) whose cuts
hand on a cell keeps `MidN` of the view.  From `softStep_tail` (`SoftStepTail.lean`) and `softStep_call`
(`SoftStepCall.lean`); the entry is no block of a bond and no `last` by `StartOK` of the open call at the entry
jump.  With it `softMid_of_mean` and `finishOpt_of_mean`: the one step left of `SoftMid` is the deferred `%mean`
(`SoftStepTries2`, kind 2, the flag path), a NAMED PREMISE, not proved.

(FREE-YES) (`CallOK.tries`, inside `AllOK`) and `SoftPre` are premises of the finish track and of the track of
the walk, not ours.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **The step with tries of a call or a tail call** (kinds 0 and 1). -/
theorem softStepTries01 : SoftStepTries01 := by
  intro need s ent giv o e g' hA hl he hr ht hk hterm hst hM hE
  obtain ⟨axs, opsC, topsC, g1, hax, hc, hnt⟩ := ht
  have hent : ent ≠ o ∧ ent ≠ e.last := ⟨(hst o e he).bond, (hst o e he).last⟩
  have hk2 := (hA.call o e he).kin
  by_cases h1 : e.kin = 1
  · exact (softStep_tail hA he h1 hax hc hnt hterm hent hM hE).1
  · exact (softStep_call hA he (by omega) hax hc hnt hterm hent hM hE).1

/-- **`SoftMid` from the premise of the walk and the step of a deferred `%mean` with tries.** -/
theorem softMid_of_mean (hP : SoftPre) (h2 : SoftStepTries2) : SoftMid :=
  softMid_of_tries hP softStepTries01 h2

/-- **`FinishOpt` from `CoerceMid`, the premise of the walk and the step of a deferred `%mean` with tries.** -/
theorem finishOpt_of_mean (hC : CoerceMid) (hP : SoftPre) (h2 : SoftStepTries2) : FinishOpt :=
  finishOpt_of_tries hC hP softStepTries01 h2

end Formalization.SkaModel.Total

#check @Formalization.SkaModel.Total.softStepTries01
#check @Formalization.SkaModel.Total.softMid_of_mean
#check @Formalization.SkaModel.Total.finishOpt_of_mean
#print axioms Formalization.SkaModel.Total.softStepTries01
#print axioms Formalization.SkaModel.Total.softMid_of_mean
#print axioms Formalization.SkaModel.Total.finishOpt_of_mean
