import proofs.Total.SoftStepCall
import proofs.Total.SoftStepCases

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step with tries of a call and of a tail call is a theorem

`softStepTries01 : SoftStepTries01`: one `softEmit` of an open call of kind 0 (`%call`) or 1 (`%tail`) whose cuts
hand on a cell keeps `MidN` of the view.  From `softStep_tail` (`SoftStepTail.lean`) and `softStep_call`
(`SoftStepCall.lean`); the entry is no block of a bond and no `last` by `StartOK` of the open call at the entry
jump.  The one step left of `SoftMid` is the deferred `%mean`
(`SoftStepTries2`, kind 2, the flag path), which is the theorem `softStepTries2` of `SoftStepMean.lean`.

(FREE-YES) (`CallOK.tries`, inside `AllOK`) and `SoftPre` are premises here.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **The step with tries of a call or a tail call** (kinds 0 and 1). -/
theorem softStepTries01 : SoftStepTries01 := by
  intro mine need s ent giv o e g' hA hl he hr ht hk hterm hst hM hE
  obtain ⟨axs, opsC, topsC, g1, hax, hc, hnt⟩ := ht
  have hent : ent ≠ o ∧ ent ≠ e.last := ⟨(hst o e he).bond, (hst o e he).last⟩
  have hk2 := (hA.call o e he).kin
  by_cases h1 : e.kin = 1
  · exact (softStep_tail hA he h1 hax hc hnt hterm hent hM hE).1
  · exact (softStep_call hA he (by omega) hax hc hnt hterm hent hM hE).1

end Formalization.SkaModel.Total
