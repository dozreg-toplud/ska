import lemmas.Hoon.DelBy
import lemmas.Hoon.Maps
import lemmas.Hoon.Mug
import lemmas.Ska.Types
import lemmas.Run.Model.Compiler.TreapMap

/-!
# The treaps of `+by` as an instance of `HoonMap`

The interpreter model of `lemmas/Ska/Interp.lean` takes maps through the class
`HoonMap`.  This file gives the instance that the pill's Nock computes on:

* `Tr ν` is a treap whose keys are atoms and whose values are of type `ν`,
  laid out by `Tr.toNoun f` as Hoon lays out a `(map @ v)` whose values are
  laid out by `f`: `~` or `[[k v] l r]`.
* `Tr.get`, `Tr.put`, `Tr.del` (with `Tr.merge`) follow `getF`, `putF`,
  `delF` (with `mergeF`) of `lemmas/Hoon/`, which the pill's `+get:by`,
  `+put:by`, `+del:by` compute: `getF_toNoun`, `putF_toNoun`, `delF_toNoun`
  say that the noun models, on `toNoun f` of a treap, are `toNoun f` of these.
  The comparisons are `gorF mug` and `morF mug` on the keys, so the shape of a
  treap never depends on its values or on `f`.
* `TreapMap mug ν` is the treaps that satisfy `IsMap mug` under every layout of
  the values, and `instance : HoonMap (TreapMap mugF)` takes `mugF`, the
  `+mug` of the pill (`Hoon/Mug.lean`).  Its laws come from the specifications
  `putF_spec`, `delF_spec`, `getF_some`, `getF_none` of the noun models.

So `HoonMap.toNoun f m` is the noun that the Hoon holds for the map `m`, and
`HoonMap.get`, `put`, `del` are what `+get:by`, `+put:by` and `+del:by` do to
that noun.
-/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel


namespace Tr

variable {ν : Type}







/-! ## The noun models on the noun of a treap -/






end Tr

/-! ## The instance -/





namespace TreapMap

variable {mug : Noun → Nat} {ν : Type}








end TreapMap


/-! ## The links, as the interpreter arms use them -/

theorem hoonMap_get (m : TreapMap mugF ν) (k : Nat) : HoonMap.get m k = m.1.get mugF k := rfl

theorem hoonMap_toNoun (f : ν → Noun) (m : TreapMap mugF ν) : HoonMap.toNoun f m = m.1.toNoun f :=
  rfl

/-- `getF` on the noun of a map is the unit of `HoonMap.get`. -/
theorem getF_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) :
    getF mugF (A k) (HoonMap.toNoun f m) = some (unitNoun f (HoonMap.get m k)) :=
  Tr.getF_toNoun mugF f k m.1

/-- `putF` on the noun of a map is the noun of `HoonMap.put`. -/
theorem putF_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (v : ν) :
    putF mugF (A k) (f v) (HoonMap.toNoun f m) = some (HoonMap.toNoun f (HoonMap.put m k v)) :=
  Tr.putF_toNoun mugF f k v m.1

/-- `delF` on the noun of a map is the noun of `HoonMap.del`. -/
theorem delF_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) :
    delF mugF (A k) (HoonMap.toNoun f m) = some (HoonMap.toNoun f (HoonMap.del m k)) :=
  Tr.delF_toNoun mugF f k m.1

/-- The noun of a map is a map. -/
theorem isMap_hoonMap (f : ν → Noun) (m : TreapMap mugF ν) : IsMap mugF (HoonMap.toNoun f m) :=
  m.2 f

end Compiler
end Formalization
