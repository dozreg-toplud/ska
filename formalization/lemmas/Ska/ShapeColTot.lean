import lemmas.Ska.ShapeColAlgFix
import lemmas.Ska.RunShape

/-!
# `+shape-collapse` and `+laze-collapse` to their fixed point (track W3)

The Hoon runs the loop of `+inter2-collapse` until a round gives its input back: no fuel, no
counter.  The models `shapeCol fuel` and `lazeCollapse fuel` (`Ska/ShapeCol.lean`,
`Ska/RunShape.lean`) take a fuel for that loop.  Here the fuel is computed from the input: the
loop runs at `fixFuel` of its own first tree (the tree `+inter1-to-inter2` makes), the bound of
`fixRet_bound` (`Ska/ShapeColAlgFix.lean`: on a tree whose sures are normal the loop returns
within `fixFuel` rounds).

* `colFuel`: `fixFuel` of the first tree, `0` where `+inter1-to-inter2` crashes;
* **`shapeColT laz less`**: `shapeCol` at `colFuel` of its tree; **`lazeCollapseT laz less`**:
  `lazeCollapse` at `colFuel` of its tree.  Each IS the fuelled model at one fuel, so a pill link
  that takes `shapeCol fuel laz less = some r` at any fuel (`sc_gate`, `lco_call`) takes
  `shapeColT laz less = some r` as it is;
* `shapeColT_eq`, `lazeCollapseT_eq`: the bind form;
* the lemmas (a fixed point found at some fuel is the one at `colFuel`, the total forms answer on
  normal trees) are in `Compiler/CompShapeColTot.lean`.

Both are computable over a computable set (`LS`): the `checks/` guards evaluate them.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S]

/-- **The rounds the loop of `+inter2-collapse` is given**: `fixFuel` of the first tree, `0` where
`+inter1-to-inter2` crashes (the collapse crashes there at every fuel). -/
def colFuel : Option I2 → Nat
  | some t => fixFuel t
  | Option.none => 0

/-- **`+shape-collapse`, to its fixed point**: `shapeCol` at `fixFuel` of its first tree. -/
def shapeColT (laz : Lazy S) (less : Cape) : Option NeedOrd :=
  shapeCol (colFuel ((l2i laz).bind (i12 less))) laz less

/-- **`+laze-collapse`, to its fixed point**: `lazeCollapse` at `fixFuel` of its first tree. -/
def lazeCollapseT (laz : Laze S) (less : Cape) : Option NeedOrd :=
  lazeCollapse (colFuel ((lazeToI1 laz).bind (i12 less))) laz less

/-- `shapeColT` as a bind: `+inter2-collapse` at `fixFuel` of the tree. -/
theorem shapeColT_eq (laz : Lazy S) (less : Cape) :
    shapeColT laz less = (i12 less (l2i laz)).bind fun t => inter2Collapse (fixFuel t) t less := by
  unfold shapeColT shapeCol
  cases i12 less (l2i laz) <;> rfl

/-- `lazeCollapseT` as a bind: `+inter2-collapse` at `fixFuel` of the tree. -/
theorem lazeCollapseT_eq (laz : Laze S) (less : Cape) :
    lazeCollapseT laz less = (i12 less (lazeToI1 laz)).bind fun t => inter2Collapse (fixFuel t) t less := by
  unfold lazeCollapseT lazeCollapse
  cases i12 less (lazeToI1 laz) <;> rfl

/-- **`+shape-collapse` (to its fixed point) keeps every predicate its steps keep**: the trap of
`+inter1-to-inter2`, `uniOrd`, `msgOrd`, `msgFix`. -/
theorem shapeColT_all {P : NeedOrd → Prop} {laz : Lazy S} {less : Cape}
    (hs : ∀ axe n, P n → P (sureLook axe n)) (hu : ∀ a b, P a → P b → P (uniOrd a b))
    (hm : ∀ a b, P a → P b → P (msgOrd a b less)) (hf : ∀ a b fs, P a → P b → P (msgFix a b fs less))
    (hp : P NeedOrd.none) {o : NeedOrd} (h : shapeColT laz less = some o) (hl : I1.AllN P (l2i laz)) : P o := by
  rw [shapeColT_eq] at h
  cases e : i12 less (l2i laz) with
  | none => rw [e] at h; cases h
  | some t =>
    rw [e] at h
    exact inter2Collapse_all less hu hm hf hp h (i12_normal less hs _ t e hl)

/-- **`+shape-collapse` keeps the author's normal form.** -/
theorem shapeColT_ordAlloc {laz : Lazy S} {less : Cape} {o : NeedOrd} (h : shapeColT laz less = some o)
    (hl : I1.AllN OrdAlloc (l2i laz)) : OrdAlloc o :=
  shapeColT_all ordAlloc_sureLook (fun _ _ => ordAlloc_uniOrd) (fun _ _ => ordAlloc_msgOrd less)
    (fun a b fs => ordAlloc_msgFix fs a b less) ordAlloc_none h hl

end Comp
end SkaModel
end Formalization
