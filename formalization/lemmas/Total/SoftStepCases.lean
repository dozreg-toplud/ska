import lemmas.Total.SoftStepNoTry
import lemmas.Total.DirePes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `SoftStepN` by cases: what is left of `SoftMid` (track TOT, run twenty-three, task 2)

`softMid_of_step : SoftPre → SoftStepN → SoftMid` (`SoftFold.lean`).  The step `SoftStepN`, one `softEmit` of an
open call, by the cases of the call:

* no recorded request: `softStep_noreq` (theorem);
* a request whose cuts hand on no cell (no try): `softStep_notry` (theorem);
* a request whose cuts hand on a cell (tries): **NOT proved**.  It is stated here by kind: `SoftStepTries01` (kind
  `%call` or `%tail`: the tries behind `last` where `+soft-free` says yes, in front of the bond with flags where it
  says no) and `SoftStepTries2` (kind `%mean`, always with flags).  Named premises, ours.

`softStepN_of_tries` assembles the step from the two; `softMid_of_tries` and `finishOpt_of_tries` carry them to
`SoftMid` and to `FinishOpt`.  Rows of the step, every case together (executed, `T/t23/new/`, the sets C*): section
26.9 of the report.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The cuts of the open call hand on a cell: `+soft-emit` makes tries. -/
def HasTries (s : GenSf TM) (e : SoftCall) : Prop :=
  ∃ axs opsC topsC g1, softAxes e.ned 1 [] = some axs ∧
    softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) s.g = some ((opsC, topsC), g1) ∧
    softTriesP topsC ≠ []

/-- **One `softEmit` of an open call with tries, of the kind `kin`**, at a state with (TERM) on single blocks and
`StartOK` of every open call at the entry jump.  Proved for the kinds 0 and 1 (`softStepTries01`,
`SoftStepTries.lean`), and for the kind 2 under the two named premises `NedPar` and `NedReq` of track RN1
(`softStepTries2`, `SoftStepMean.lean`, run twenty-five). -/
def SoftStepTriesK (kin : Nat → Prop) : Prop :=
  ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (ent : Nat) (giv : List Nat) (o : Nat) (e : SoftCall)
    (g' : Comp.Gen TM),
    AllOK need s → (∀ l, HoonMap.get s.sofp l = none) → HoonMap.get s.soft o = some e → e.req ≠ [] →
    HasTries s e → kin e.kin →
    TermL s.g.blocks s.g.bo → (∀ x e', HoonMap.get s.soft x = some e' → StartOK s x e' (jmp0 ent)) →
    MidN s.g ent giv (reqOps s.soft) → softEmit o e s.g = some ((), g') →
    MidN g' ent giv (reqOps (HoonMap.del s.soft o))

/-- **The step with tries of a call or a tail call** (kinds 0 and 1): a theorem since run twenty-four
(`softStepTries01`, `SoftStepTries.lean`). -/
def SoftStepTries01 : Prop := SoftStepTriesK fun k => k ≠ 2

/-- **The step with tries of a deferred `%mean`** (kind 2): since run twenty-five a theorem under `NedPar` and
`NedReq` (`softStepTries2 : NedPar → NedReq → SoftStepTries2`, `SoftStepMean.lean`); provable as stated only since
the Hoon round of 2026-12-22, which keeps the goal's ops in the epilogue block. -/
def SoftStepTries2 : Prop := SoftStepTriesK fun k => k = 2

/-- **`SoftStepN` from the two steps with tries**: the calls with no request and with no try are theorems. -/
theorem softStepN_of_tries (h01 : SoftStepTries01) (h2 : SoftStepTries2) : SoftStepN := by
  intro need s ent giv o e g' hA hl he hterm hst hM hE
  by_cases hr : e.req = []
  · exact softStep_noreq hA he hr hM hE
  · by_cases ht : HasTries s e
    · by_cases hk : e.kin = 2
      · exact h2 need s ent giv o e g' hA hl he hr ht hk hterm hst hM hE
      · exact h01 need s ent giv o e g' hA hl he hr ht hk hterm hst hM hE
    · refine (softStep_notry hA he hr (fun axs opsC topsC g1 hax hc => ?_) hM hE).1
      cases hn : softTriesP topsC with
      | nil => rfl
      | cons t ts => exact absurd ⟨axs, opsC, topsC, g1, hax, hc, by rw [hn]; exact List.cons_ne_nil _ _⟩ ht

/-- **`SoftMid` from the premise of the walk and the two steps with tries.** -/
theorem softMid_of_tries (hP : SoftPre) (h01 : SoftStepTries01) (h2 : SoftStepTries2) : SoftMid :=
  softMid_of_step hP (softStepN_of_tries h01 h2)

/-- **`FinishOpt` from `CoerceMid`, the premise of the walk and the two steps with tries.** -/
theorem finishOpt_of_tries (hC : CoerceMid) (hP : SoftPre) (h01 : SoftStepTries01) (h2 : SoftStepTries2) :
    FinishOpt :=
  finishOpt_of_two hC (softMid_of_tries hP h01 h2)

end Formalization.SkaModel.Total
