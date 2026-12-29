import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.Compiled
import proofs.Sound.Nary.Support

/-! The actual gates and traps of +trim-inputs. Each subformula is
named to expose one iteration at a time in the evaluator. -/
namespace Formalization.Link.Entries.Trim
open Nock Gate

theorem trim_body : trimFol = trimBody := by
  unfold trimFol trimArm plainBody optimizeContext
  kernel_rfl

end Formalization.Link.Entries.Trim
