import core.Nock
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- `unproxy`: a proxy register is read as its definition. -/
def unproxy (cond : Map (Nat × List Nat)) (r : Nat) : Nat :=
  match HoonMap.get cond r with
  | some e => e.1
  | Option.none => r

end Comp
end SkaModel
end Formalization
