import lemmas.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLeap

/-!
# The arms that `%6` reads for a goal `%next`, without the state

`+pass` (with `+pass-both`, `+pass-bomb`, `+pass-then`, `+pass-edit`): the
parts of the product of a formula that are parts of its subject as they
stand.  `+whole`: whether the product of a formula is always in one
register.  `+need-cut`, `+need-from`, `+lazy-leap`, `+leap`: what the lazy
blocks of a goal need of a part that both branches of a fork take from one
place of the subject.  `+this-only`, and `+soft-fork` with the soft map and
the test `+sound` as parameters.

`none` is a crash: `+gep` on a zero axis, `+cap` of a zero axis.  `+peg` is
`Hoon.pegF`, which is total; the Hoon crashes on a zero axis there, which
these arms never pass (the axes come from `[0 a]` with `a` not zero and from
`+peg` and `+gep` of such axes).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S]

/-! ## `+pass` -/











/-! ## `+whole` -/


/-! ## `+need-cut`, `+need-from` -/



/-! ## `+lazy-leap`, `+leap` -/





/-! ## `+this-only`, `+soft-fork` -/



end Comp
end SkaModel
end Formalization
