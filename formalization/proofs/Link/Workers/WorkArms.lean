import proofs.generated.ArmParts.WorkerCut
import proofs.Link.Workers.Step
import proofs.Link.Library.JugOps
import proofs.Link.Library.TSet
import proofs.Sound.Analysis.BakeGraph

/-! The two worklists inside the actual +workers arm. -/
namespace Formalization.Link.Workers.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue

theorem workers_body : workersFol = driverBody := by
  unfold workersFol plainBody workersArm
  kernel_rfl

end Formalization.Link.Workers.Work
