import proofs.Link.Workers.Builder
import proofs.Sound.Run.BellsFinish
import proofs.Sound.Optimizer.BellsPasses
namespace Formalization.SkaModel.BL
open Nock Hoon Formalization.Compiler Comp Comp.Lazy RunSpec Raw Raw.RawStGenCheck Total
open Formalization.Link.Workers.Run
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable {P : Bell → Prop}

theorem ok_rebuildS : Ok.ok P (@Comp.rebuildS TM _) := by bl_def Comp.rebuildS

theorem ok_workerLoopS : Ok.ok P (@Comp.workerLoopS TM _) := by
  intro o ho blk hblk sof hsof x hx ned hned
  induction ned generalizing x with
  | _ => (repeat intro _); unfold Comp.workerLoopS; (try dsimp only); bl_run

theorem ok_workerSureS : Ok.ok P (@Comp.workerSureS LS _ TM _) := by
  bl_def Comp.workerSureS
  all_goals exact laxOpen_eq (by assumption)

theorem ok_workerLazyS : Ok.ok P (@Comp.workerLazyS LS _ TM _) := by bl_def Comp.workerLazyS

theorem ok_writeSoft : Ok.ok P writeSoft := by bl_def writeSoft

theorem ok_blocks : Ok.ok P blocks := by
  (repeat intro _)
  unfold blocks jumpBlob callBlob
  bl_run

theorem ok_argStep : Ok.ok P argStep := by bl_def argStep

theorem ok_invoke (L j) : Ok.ok P (Link.Workers.Run.invoke L j) := by bl_def Link.Workers.Run.invoke

theorem ok_stepS : Ok.ok P stepS := by
  intro env _ snd _ R hR nm hn goal _ region _
  cases nm <;> simp only [stepS] <;> bl_run


theorem ok_runWorker (L j mode k v) : Ok.ok P (Link.Workers.Run.run L j mode k v) := by
  induction k generalizing v with
  | zero =>
    intro nm hn goal _ region _
    exact ok_crashS
  | succ k ih =>
    intro nm hn goal _ region _
    cases nm
    case n2 p q info =>
      rcases info with _ | ⟨who,key,a⟩ <;> simp only [Link.Workers.Run.run,Link.Workers.Run.step] <;> bl_run
    all_goals simp only [Link.Workers.Run.run,Link.Workers.Run.step] <;> bl_run

end Formalization.SkaModel.BL
