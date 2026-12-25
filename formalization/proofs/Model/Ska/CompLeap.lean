import core.Nock
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.

-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S]

/-! ## `+need-from` -/

/-- `+need-from`: a need of a noun as the need of the noun that holds it at `axe`.  `none` is
the crash of `+cap` on the axis 0. -/
def needFrom (axe : Nat) (ned : Need) : Option Need :=
  if ned = Need.none then some ned else
  if axe = 0 then Option.none else some (fromPath ned axe)

end Comp
end SkaModel
end Formalization
