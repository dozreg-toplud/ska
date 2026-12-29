import proofs.Link.Workers.Model
import proofs.Sound.Run.DropDefs

namespace Formalization.SkaModel.DK
open Comp Total Formalization.Link.Workers.Run
open Raw RawStGenCheck
set_option maxHeartbeats 3800000
set_option maxRecDepth 32000

theorem ok_stepS : Ok.ok Total.stepS := by
  intro env _ snd _ R hR nm _
  cases nm <;> intro goal _ region _ <;> simp only [Total.stepS] <;> dk_run

theorem ok_writeSoft : Ok.ok writeSoft := by dk_def writeSoft
theorem ok_blocks : Ok.ok blocks := by dk_def blocks
theorem ok_argStep : Ok.ok argStep := by dk_def argStep
theorem ok_invoke : Ok.ok invoke := by dk_def invoke
theorem ok_workerStep : Ok.ok Link.Workers.Run.step := by dk_def Link.Workers.Run.step

theorem ok_workerRun : Ok.ok Link.Workers.Run.run := by
  intro L _ j _ mode _ k _
  induction k with
  | zero => intro _ _ _ _ _ _ _ _; simp only [Link.Workers.Run.run]; dk_run
  | succ k ih => exact ok_workerStep L trivial j trivial mode trivial _ (ih trivial)

end Formalization.SkaModel.DK

namespace Formalization.Link.Workers.Run
open SkaModel SkaModel.Total

instance run_drop (L j mode k offer nm goal region) :
    KeepsDropS (run L j mode k offer nm goal region) :=
  ⟨fun s r h => (DK.ok_workerRun L trivial j trivial mode trivial k trivial offer trivial nm trivial goal
    trivial region trivial).keep s r.1 r.2 h⟩

end Formalization.Link.Workers.Run
