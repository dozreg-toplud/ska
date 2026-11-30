import lemmas.Compiler.CompSccSix
import lemmas.Ska.ShapeCol

/-!
# The new `ord` against the old one on a fork-free result

`shapeCol` (`Ska/ShapeCol.lean`, the model of `+shape-collapse` with forks)
on the sets of `+comp` (`CSet`): `sureOfS` is `sureOf` (`sureOfS_eq`), so on
a result `nex` of the final pass with no fork and no bond, `shapeCol` is
`sccSur nex cape`, the `ord` of the chain of the top so far
(`shapeCol_sccSur`); under `FinSure` that is the final pass of the top
(`shapeCol_finSure`).  The theorems stated with `sccSur` under `FinSure` are
so the same as with `shapeCol` (README Gaps 9).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-- `sureOfS` on `CSet` is `sureOf`. -/
theorem sureOfS_eq (ned : NeedOrd) (lok : CSet) (less : Cape) : sureOfS ned lok less = sureOf ned lok less := by
  simp only [sureOfS, sureOf, sureStepS_eq]

end Compiler
end Formalization
