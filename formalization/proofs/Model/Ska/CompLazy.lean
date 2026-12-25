import core.Nock
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- `$lazy-way` (Hoon line 2910): the forks that a lazy block lies under, the outermost first, each named by the
block `f` of its yes branch, with the side `y` (yes or no). -/
abbrev LazyWay := List (Nat × Bool)

/-- `$lazy-ent` (Hoon line 2911): the lazy block `o`, its way, and the sure need that is met in it. -/
structure LazyEnt (S : Type) where
  o : Nat
  way : LazyWay
  sure : Sure S

/-- `$need-lazy` (Hoon line 2912): the sure need, met at the target, and one list of entries. -/
structure Lazy (S : Type) where
  sure : Sure S
  ents : List (LazyEnt S)

namespace Lazy

variable {S : Type}

/-- `(lazy-from-need ned)` with looks: `[sure ~]`. -/
def ofSure (s : Sure S) : Lazy S := ⟨s, []⟩

end Lazy

end Comp
end SkaModel
end Formalization
