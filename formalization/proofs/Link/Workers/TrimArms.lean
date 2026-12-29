import proofs.generated.ArmParts.WorkerCut
import proofs.Link.Workers.Compiled
import proofs.Sound.Workers.Support

/-! The actual gates and traps of +trim-worker. Each subformula is
named to expose one iteration at a time in the evaluator. -/
namespace Formalization.Link.Workers.Trim
open Nock Gate

theorem trim_body : trimFol = trimBody := by
  unfold trimFol trimArm plainBody optimizeContext
  kernel_rfl

end Formalization.Link.Workers.Trim
