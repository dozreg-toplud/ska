import lemmas.Compiler.TreapList
import lemmas.Ska.CompRingHint

/-!
# The treap keeps the order of its keys: `+to-straight` on `TreapMap mugF` commutes with the erasure of the rings (track R2)

* **`keysCongr_treap`**: `KeysCongr (TreapMap mugF)` (`Ska/CompRingStraight.lean`), from the
  key-order law `treapMap_keys_congr` (`TreapList.lean`: a treap's shape is fixed by its keys, at
  any `mug`, so also where two labels have one mug).
* **`straightErase_treap`**: `StraightErase (TreapMap mugF)`, the statement `RingLeaves.eraseU` /
  `eraseF` were reduced to by track R.

With `keysCongr_treap`, `Comp.ringsU`, `Comp.ringsF` (`CompRingStraight.lean`) and `Comp.ringsH`
(`CompRingHint.lean`) are theorems on the pill's maps: the four fields of `RingLeaves`
(`Glue/RingLeavesR.lean`) and the former fields `erase`, `uniform` of `GateRestH`
(`Glue/UnaryGate8.lean`).
-/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel

/-- **The order of the keys of a treap depends only on the set of its keys.** -/
theorem keysCongr_treap : Comp.KeysCongr (TreapMap mugF) := fun a b h => treapMap_keys_congr a b h

/-- **`+to-straight` on the pill's maps commutes with the erasure of the rings.** -/
theorem straightErase_treap : Comp.StraightErase (TreapMap mugF) := Comp.straightErase_of_keys keysCongr_treap

end Compiler
end Formalization
