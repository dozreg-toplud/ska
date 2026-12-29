import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.Step
import proofs.Link.Library.JugOps
import proofs.Link.Library.TSet
import proofs.Sound.Analysis.BakeGraph

/-! The two worklists inside the actual +compile-nary arm. -/
namespace Formalization.Link.Entries.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue

theorem compileNary_body : compileNaryFol = driverBody := by
  unfold compileNaryFol plainBody compileNaryArm
  kernel_rfl

end Formalization.Link.Entries.Work
