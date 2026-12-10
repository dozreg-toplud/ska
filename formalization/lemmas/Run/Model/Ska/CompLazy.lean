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

/-- `$need-lazy`: the sure need, the forks (the yes and the no branch, each a
lazy block and the lazy need taken there) and the bonds (a lazy block and the
lazy need taken there). -/
inductive Lazy (S : Type) where
  | mk (sure : Sure S) (fork : List ((Nat × Lazy S) × (Nat × Lazy S))) (bond : List (Nat × Lazy S))

namespace Lazy

variable {S : Type}

def sure : Lazy S → Sure S
  | mk s _ _ => s

def fork : Lazy S → List ((Nat × Lazy S) × (Nat × Lazy S))
  | mk _ f _ => f

def bond : Lazy S → List (Nat × Lazy S)
  | mk _ _ b => b

/-- `(lazy-from-need ned)` with looks: `[sure ~ ~]`. -/
def ofSure (s : Sure S) : Lazy S := mk s [] []

variable [HoonSet S]

end Lazy

end Comp
end SkaModel
end Formalization
