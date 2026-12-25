import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRunLC
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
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

open Nock Lazy

/-- A library for formulas without hints and scries: the library of executed examples (`#eval`, `#guard`, `decide`),
which take it by `local instance : LibAt libRow := ⟨⟩`.  No law reads it. -/
def libRow : Lib := ⟨fun _ _ => Option.none, fun _ => Option.none, fun _ _ => Option.none, fun _ => A 0⟩

/-- **The library the laws stand at**, as an instance of the section: a file of laws opens with
`variable {libS : Lib} [LibAt libS]`, a law that names the library takes the two, so it holds at every library, and
the top takes it at the pill's library by `law (libS := lib)` under `haveI : LibAt lib := ⟨⟩`.  There is NO global
instance. -/
class LibAt (lib : outParam Lib) : Prop

/-- **The library of the section** (`LibAt`).  No law reads a field of it. -/
@[reducible] def libT {lib : Lib} [LibAt lib] : Lib := lib

variable {Map : Type → Type} [HoonMap Map]

variable {S : Type} [HoonSet S] [HoonMapKeys Map]

end Comp
end SkaModel
end Formalization
