import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompLazy.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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
