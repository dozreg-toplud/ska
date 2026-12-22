import core.Nock
import lemmas.Run.Model.Compiler.CompSetTreapKeys
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRunLC
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompDirect.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- A library for formulas without hints and scries: the library of the EXECUTED ROWS (`#eval`, `#guard`,
`decide`), which take it by `local instance : LibAt libRow := ⟨⟩`.  No law reads it. -/
def libRow : Lib := ⟨fun _ _ => Option.none, fun _ => Option.none, fun _ _ => Option.none, fun _ => A 0⟩

/-- **The library the laws stand at**, as an instance of the section: a file of laws opens with
`variable {libS : Lib} [LibAt libS]`, a law that names the library takes the two, so it holds at every library, and
the top takes it at the pill's library by `law (libS := lib)` under `haveI : LibAt lib := ⟨⟩`.  There is NO global
instance. -/
class LibAt (lib : outParam Lib) : Prop

/-- **The library of the section** (`LibAt`).  The name is historic: until 2026-12-22 `libT` was a constant, the
library that `libRow` is now; no law ever read a field of it. -/
@[reducible] def libT {lib : Lib} [LibAt lib] : Lib := lib

variable {Map : Type → Type} [HoonMap Map]

variable {S : Type} [HoonSet S] [HoonMapKeys Map]

end Comp
end SkaModel
end Formalization
