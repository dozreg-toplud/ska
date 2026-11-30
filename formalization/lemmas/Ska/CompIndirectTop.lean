import lemmas.Ska.CompIndirect

/-!
# The whole-subject code at its entry, for any run

README Gaps 12.11 (fifteenth session).  `finishLU_compDone` (`CompWholeTop.lean`)
takes the run for `%done` from `gen0` with `RunOKV`, whose `sem` is the
value of a pure nomm.  `finishTop_gen` is its proof with the run's facts
apart: the fields of `RunOKV` that are about the state (`TopS`), and the
`sem` as any property `Φ` of what the code does from the run's jump, on
every program that agrees with the run's blocks.  The code of a call meets
it with `Φ` the forward contract against the oracle.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The fields of `RunOKV` for `%done` from `gen0` that are about the state:
all but `sem`, `nec` and `size`, with `ent` as the jump having no arguments. -/
structure TopS (g1 : Gen Map) (nex : NextL S) : Prop where
  ext : Ext gen0 g1
  grow : GrowU gen0 g1
  cfr : CondFresh gen0 g1
  lo : 1 ≤ nex.th.there
  hi : nex.th.there < g1.bo
  args : nex.th.args = []
  regs : ∀ r, NMem nex.laz.sure.ned r → (gen0 : Gen Map).re ≤ r ∧ r < g1.re
  dist : Distinct nex.laz.sure.ned
  eregs : ∀ e ∈ entries nex.laz, Distinct e.2.sure.ned ∧
    ∀ r, NMem e.2.sure.ned r → (gen0 : Gen Map).re ≤ r ∧ r < g1.re
  labs : ∀ e ∈ entries nex.laz, (gen0 : Gen Map).bo ≤ e.1 ∧ e.1 < nex.th.there ∧
    ∃ th, HoonMap.get g1.blocks e.1 = some ⟨[], [], Termin.hop th⟩
  nodup : ((entries nex.laz).map Prod.fst).Nodup
  ncond : ∀ r, NMem nex.laz.sure.ned r → HoonMap.get g1.cond r = Option.none
  econd : ∀ e ∈ entries nex.laz, ∀ r, NMem e.2.sure.ned r → HoonMap.get g1.cond r = Option.none

/-! ## The blocks before the runs of the indirect call -/

end Comp
end SkaModel
end Formalization
