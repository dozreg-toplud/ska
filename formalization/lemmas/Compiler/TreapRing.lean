import lemmas.Compiler.TreapList
import lemmas.Ska.CompRingHint
import lemmas.Ska.CompRingSoft

/-!
# The treap keeps the order of its keys: `+to-straight` on `TreapMap mugF` commutes with the erasure of the rings (track R2)

* **`keysCongr_treap`**: `KeysCongr (TreapMap mugF)` (`Ska/CompRingStraight.lean`), from the
  key-order law `treapMap_keys_congr` (`TreapList.lean`: a treap's shape is fixed by its keys, at
  any `mug`, so also where two labels have one mug).
* **`straightErase_treap`**: `StraightErase (TreapMap mugF)`, the statement `RingLeaves.eraseU` /
  `eraseF` were reduced to by track R.

* **`tapMap_treap`**: `TapMap TreapMap.tap` (`Ska/CompRingSoft.lean`): the listing of `+tap:by` maps
  with the values (`Tr.tapL_mapV`) and lists the pairs of the map; what the soft model's
  `+soft-done` asks of the listing of `soft.gen` (`Comp.ringsS`).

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

/-- **The listing `+tap:by` of a treap maps with its values.** -/
theorem tapMap_treap : Comp.TapMap (Map := TreapMap mugF) TreapMap.tap where
  map f m m' h := by
    let m2 : TreapMap mugF Comp.SoftCall := ⟨m.1.mapV f, fun l => by rw [Tr.toNoun_mapV]; exact m.2 _⟩
    have e : m' = m2 := TreapMap.ext m' m2 fun k => by
      have hk := h k
      show m'.1.get mugF k = (m.1.mapV f).get mugF k
      rw [Tr.get_mapV]
      exact hk
    rw [e]
    exact Tr.tapL_mapV f m.1
  mem m x hx := (TreapMap.mem_tap m x.1 x.2).mp hx

end Compiler
end Formalization
