import lemmas.Ska.Contract
import lemmas.Run.Run

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Related frames are the same frame up to the content of mean frames (track FIN, run eighteen)

`Sound` (`lemmas/Ska/Contract.lean`) relates the trace of the code and the trace of `+mink` by `FrameRel`, and
their tones by `ToneRel`; the laws of (RUN) compare outcomes up to `blur` (`lemmas/Run/Run.lean`).  One direction
between the two is free, and is what the walk to `ContractFwdAt` takes on the way IN (the code is entered with a
trace `ti` that stands for the trace `tm` of `+mink`):

* `FrameRel.blurFrame`: related frames have the same `blurFrame`;
* `forall2_frameRel_blur`: related traces have the same `map blurFrame`;
* `ToneRel.blur`: related tones are the same outcome up to `blur`.

The other direction (from `blur` to `ToneRel`) does not hold: the content of the code's `%meac` and `%meaf`
frames has to be right (`FrameRel.meac`, `FrameRel.meaf`).
-/

namespace Formalization
namespace SkaModel

open Nock Formalization.SkaModel.RunSpec

/-- **Related frames have the same `blurFrame`.** -/
theorem FrameRel.blurFrame {lib : Lib} {N : Needs} {fi fm : Frame} (h : FrameRel lib N fi fm) :
    RunSpec.blurFrame fi = RunSpec.blurFrame fm := by
  cases h with
  | same _ => rfl
  | meaf _ _ _ _ _ _ => simp [RunSpec.blurFrame]
  | meac _ => simp [RunSpec.blurFrame]
  | mear _ => simp [RunSpec.blurFrame]

/-- **Related traces have the same `map blurFrame`.** -/
theorem forall2_frameRel_blur {lib : Lib} {N : Needs} {ti tm : Trace} (h : Forall2 (FrameRel lib N) ti tm) :
    ti.map RunSpec.blurFrame = tm.map RunSpec.blurFrame := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, hab.blurFrame, ih]

/-- **Related tones are the same outcome up to the content of mean frames.** -/
theorem ToneRel.blur {lib : Lib} {N : Needs} {ton r : Tone} (h : ToneRel lib N ton r) :
    RunSpec.blur (some ton) = RunSpec.blur (some r) := by
  cases h with
  | zero p => rfl
  | one p => rfl
  | two ht =>
    show some (Tone.two _) = some (Tone.two _)
    rw [forall2_frameRel_blur ht]

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.FrameRel.blurFrame
#print axioms Formalization.SkaModel.forall2_frameRel_blur
#print axioms Formalization.SkaModel.ToneRel.blur
