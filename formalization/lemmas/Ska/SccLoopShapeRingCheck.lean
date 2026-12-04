import lemmas.Ska.SccLoopShapeCheck
import lemmas.Ska.SccLoopShapeRingData

/-! # The order of the looks: `ring6`, where the list set and the treap differ (track I20)

`+sure-of` and `+laze-may` go through `+inter1-to-inter2`, which folds the looks `lok` with
`+rep:in`: in the order of the treap (the node, its left subtree, its right subtree).  The step
does not commute: a look at a noun that is `%none` makes it `%this`, a look below a `%this` makes
it `%both`, and a look at a noun that is a cell already changes nothing.  So the looks `{2, 4}`
give `[[%both this none] none]` in the order `2, 4` and `[[this none] none]` in the order `4, 2`.
The compiler's value is therefore a function of the treap, that is of the mugs of the axes.

The data (`SccLoopShapeRingData.lean`, the MANIFEST row `shaperingdata`): the five sweep compiles
of the SCC of `p` at `ring6` of `tools/hoon/sccloop.py --ring`

    ++  p  ~/  %p  |=(s=[[a=* b=*] [c=* d=*]] =+(x=-.a.s (p [[b.s a.s] [+.b.s c.s]])))

dumped with every set of the `laze` in the order of `+rep:in` (`sccreal.py --shape-lean .. --rep`).
At the first compile (`%may`) the looks are `{7, 24, 25, 26, 48, 51}` and the three orders give
three values for the need of `[a b]`:

    +rep:in   24 51 26 7 48 25   [[%both this none] [none this]]         the compiler's
    sorted    7 24 25 26 48 51   [[%both this none] [%both none this]]
    LS        48 25 24 51 26 7   [[this none] [%both none this]]         the model over `LS`

Checked here:
* over `TSet` (`Compiler/CompSetTreap.lean`: the computable canonical treap, in the order of the
  theorems' `CSet` by `ts_toList_cs`) the model's run gives the dumped `laze` with every set IN THE
  COMPILER'S ORDER (`runOk TSet id`), and `lazeRealG` gives the compiler's `(collapsed, sur)` at
  all five compiles (`colOk TSet`);
* over the list set `LS` the run lists the sets in the same order: since I21's cure (track X7,
  2026-12-04) `LS`'s `toList` and `FM`'s `keys` are `canonKeys`, the pre-order of the canonical
  treap, so `LS` folds as `TSet` does.  The seven controls of I20 that stated the INSERTION order
  of `LS` (the order `2, 4` of the smallest pair, the looks of `LS`, `runOk LS` and `colOk LS`
  false, `abOf` of the sorted and of the `LS` list, and the last guard's two `!=`) are deleted:
  over the cured `LS` every list of the same members gives the compiler's value.  The table above
  is the record of what the insertion order gave. -/

namespace Formalization.SkaModel.SccLoop.ShapeRingCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck (norm)
open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)
open Formalization.SkaModel.SccLoop.ShapeCheck (runOk colOk decode runOf)
open Formalization.SkaModel.SccLoop.ShapeRingData
open Formalization.Compiler (TSet)

/-! The smallest pair of looks, in the treap's order (`4, 2`): one register. -/
#guard sureOfS NeedOrd.none (⟨[4, 2]⟩ : LS) Cape.no
  = some (NeedOrd.pair (NeedOrd.pair NeedOrd.this NeedOrd.none) NeedOrd.none)

#guard recs.length = 5
#guard recs.map (·.must) = [false, true, true, true, true]
#guard recs.all fun r => r.cs == "ring6" && r.b == 199275308

/-! Over the treap: the compiler's order of every set, and the compiler's value. -/
#guard recs.all (runOk TSet id codes)
#guard recs.all (colOk TSet codes)

/-- The looks of `sure.l` of the model's run over the set `S`, in the order of the fold. -/
def loks (S : Type) [HoonSet S] (r : ShapeRec) : Option (List Nat) :=
  (decode r).bind fun d => (runOf S codes r d).map fun p => HoonSet.toList p.1.sure.lok

#guard recs.map (loks TSet) = [some [24, 51, 26, 7, 48, 25], some [26, 7, 48], some [26, 7, 48],
  some [26, 7, 48], some [26, 7, 48]]

/-! Over the cured list set: the same sets in the same order. -/
#guard recs.all fun r => (loks TSet r).map norm == (loks LS r).map norm

/-- The need of `[a b]` (the head of the sample of the gate) that `+sure-of` gives at the `%may`
compile with the looks folded in the order `l`. -/
def abOf (l : List Nat) : Option NeedOrd :=
  (decode s0).bind fun d => (sureOfS NeedOrd.none (⟨l⟩ : LS) d.cape).map fun n => ordHed (ordHed (ordTel n))

/-! The compiler's order gives the compiler's `sur`. -/
#guard abOf [24, 51, 26, 7, 48, 25]
  = some (NeedOrd.pair (NeedOrd.both NeedOrd.this NeedOrd.none) (NeedOrd.pair NeedOrd.none NeedOrd.this))

end Formalization.SkaModel.SccLoop.ShapeRingCheck
