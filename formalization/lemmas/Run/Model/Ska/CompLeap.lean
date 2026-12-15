import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompLeap.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them.

Relink of 2026-12-15 (Hoon of `005da1b5`): the arms `+pass`, `+whole`, `+need-cut`, `+lazy-leap`, `+leap`,
`+this-only` and `+soft-fork` are deleted from the compiler, and their models from this file.  `+need-from` stays. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S]

/-! Relink of 2026-12-15 (Hoon of `005da1b5`): the arms `+pass`, `+whole`, `+need-cut`, `+lazy-leap`, `+leap`,
`+this-only` and `+soft-fork` are deleted from the compiler, and their models from this file.  `+need-from` stays. -/

/-- `+need-from` (Hoon line 6276): a need of a noun as the need of the noun that holds it at `axe`.  `none` is
the crash of `+cap` on the axis 0. -/
def needFrom (axe : Nat) (ned : Need) : Option Need :=
  if ned = Need.none then some ned else
  if axe = 0 then Option.none else some (fromPath ned axe)

end Comp
end SkaModel
end Formalization
