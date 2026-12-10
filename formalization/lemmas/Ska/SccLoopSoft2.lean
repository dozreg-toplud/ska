import lemmas.Ska.SccLoopSoft
import lemmas.Ska.MedeSpec
import lemmas.Ska.CompHintArms
import lemmas.Run.Model.Ska.SccLoopSoft2

/-! # `runLCS2`: `runLCS` with `+crash-need` asking at a soft block (README Gaps 21.20)

`+crash-need` (`desk/lib/nock-compilation.hoon` line 5967) is called by `+mede` (`%1` on
`%next`, lines 5881 and 5886: an immediate atom where a cell is needed) and by
`+collapse-lazy-atom` (`%3`, `%4`, `%5` on `%next`, line 5941: the register of the atom).  At a
soft block (`(~(has by soft.gen) o)`) it does not emit `%cel` and the fill but asks `+soft-ask`:
`[src ned]` in front of `req` (for an immediate, after `[%imm n r]` into a new register `r`).
The models `medeL` / `collapseLazyAtomL` of `runLCS` (`crashNeed`) never ask: they emit the
crash in the soft block.  On the real compiler 7 of the 8 extra cases of `sccreal.py --extra`
record such a `req` in the `%done` run (`SccLoopSoft2Check.lean`); `runLCS` leaves it empty.

Every other read of `soft.gen` in `+run` against `runLCS` (unchanged here):
* `+kern` line 5090 `(~(has by soft.gen) o-laz)` → `soft-ask`: `kernS`, same;
* `+soft-ask` line 5233 (`?:  dropping  gen`, `+jab:by`): `softAsk`, same;
* `+soft-fork` line 5244 (bonds at soft blocks, `!&((sound q ned) (sound r ned))`): `softFork`, same;
* `+soft-less` line 5281 (`murn` dropping the bonds at soft blocks): `softLess`, same;
* the call, line 4052 `(~(has by soft.gen) call-block)` → `+soft-bond`: `callLS`, same;
* `+coerce-lazy` line 6836 (in `finish`, not `+run`): `sureLoopS`, same. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

-- END gen runlch:s2hint

end Comp
end SkaModel
end Formalization
