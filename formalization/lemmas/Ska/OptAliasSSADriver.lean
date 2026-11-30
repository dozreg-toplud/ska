import lemmas.Ska.OptAliasSSADead

/-!
# The driver with the proved pass fields of `SSAKeepR`

`ssk_rub`, `ssk_mid` and `ssk_dead` discharge the fields `rub`, `middle` and
`dead` of `SSAKeepR` (`ssaKeepR_of`), so **`optimize_keeps_ssaH`** assumes of
the passes of the loop only `HopsSSA`: that `+remove-hops` keeps `AliasSSAB`.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- The field `hops` of `SSAKeepR`: `+remove-hops` keeps `AliasSSAB`. -/
def HopsSSA (Map : Type → Type) [HoonMap Map] [MapKeys Map] (fuel : Nat) : Prop :=
  ∀ (bl : Map Blob) topo rev ch bl', DInvT bl → TopoInv bl topo rev → AliasSSAB bl →
    removeHops fuel bl rev topo = some (ch, bl') → AliasSSAB bl'

end Opt
end SkaModel
end Formalization
