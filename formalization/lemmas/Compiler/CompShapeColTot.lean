import lemmas.Compiler.CompShapeColFuel
import lemmas.Ska.ShapeColTot

/-!
# The collapses to their fixed point: determinism and totality (track W3)

`shapeColT` and `lazeCollapseT` (`Ska/ShapeColTot.lean`) run the loop of `+inter2-collapse` at
`fixFuel` of the first tree.

* `fixLoop_det`, **`inter2Collapse_det`**: the loop and the collapse give one answer at every fuel
  where they answer (`fixLoop_mono` both ways); so `shapeCol_det`, and `shapeColT` agrees with
  `shapeCol` at every fuel where both answer, with no premise;
* **`inter2Collapse_fix`**, **`shapeColT_of`**: a fixed point found at some fuel is the one at
  `fixFuel`, on a normal tree (`fixRet_bound`);
* **`shapeColT_some`**, **`lazeCollapseT_some`**: the total forms answer where `+inter1-to-inter2`
  does and the first tree is normal (`I1.AllN`, every sure need of the `need-inter1` normal:
  `l2i_normal` gives it from the lazy need, `i12_normal` carries it to the tree).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-- **The loop of `+inter2-collapse` has one answer** at every fuel where it answers. -/
theorem fixLoop_det (less : Cape) {n m : Nat} {t r r' : I2} (h : fixLoop less n t = some r)
    (h' : fixLoop less m t = some r') : r = r' := by
  have e1 := fixLoop_mono less n (max n m) (Nat.le_max_left _ _) t r h
  have e2 := fixLoop_mono less m (max n m) (Nat.le_max_right _ _) t r' h'
  rw [e1] at e2
  exact Option.some.inj e2

/-- **`+inter2-collapse` has one answer** at every fuel where it answers. -/
theorem inter2Collapse_det (less : Cape) {n m : Nat} {t : I2} {o o' : NeedOrd}
    (h : inter2Collapse n t less = some o) (h' : inter2Collapse m t less = some o') : o = o' := by
  unfold inter2Collapse at h h'
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f', hf', h'⟩ := Option.bind_eq_some_iff.1 h'
  rw [fixLoop_det less hf hf'] at h
  rw [h] at h'
  exact Option.some.inj h'

/-- **`+inter2-collapse` answers at `fixFuel`** on a tree whose sures are normal. -/
theorem inter2Collapse_fix_some (less : Cape) {t : I2} (hn : I2.All (fun s => ordNormal s = true) t) :
    (inter2Collapse (fixFuel t) t less).isSome := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (fixRet_bound less t hn)
  exact inter2Collapse_some less _ t f hf

/-- **A fixed point found at some fuel is the one at `fixFuel`**, on a tree whose sures are
normal. -/
theorem inter2Collapse_fix (less : Cape) {n : Nat} {t : I2} {o : NeedOrd}
    (hn : I2.All (fun s => ordNormal s = true) t) (h : inter2Collapse n t less = some o) :
    inter2Collapse (fixFuel t) t less = some o := by
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (inter2Collapse_fix_some less (t := t) hn)
  rw [ho', inter2Collapse_det less ho' h]

variable {S : Type} [HoonSet S]

/-- **`+shape-collapse` has one answer** at every fuel where it answers (so `shapeColT`, which is
`shapeCol` at one fuel, agrees with it wherever both answer). -/
theorem shapeCol_det {laz : Lazy S} {less : Cape} {n m : Nat} {o o' : NeedOrd}
    (h : shapeCol n laz less = some o) (h' : shapeCol m laz less = some o') : o = o' := by
  unfold shapeCol at h h'
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t', ht', h'⟩ := Option.bind_eq_some_iff.1 h'
  rw [ht] at ht'
  cases Option.some.inj ht'
  exact inter2Collapse_det less h h'

/-- **The total form from a fuel**: where `shapeCol` answers at some fuel and the `need-inter1` of
the lazy need is normal, `shapeColT` gives the same shape. -/
theorem shapeColT_of {laz : Lazy S} {less : Cape} {n : Nat} {o : NeedOrd}
    (h : shapeCol n laz less = some o) (hn : I1.AllN (fun s => ordNormal s = true) (l2i laz)) : shapeColT laz less = some o := by
  unfold shapeCol at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
  rw [shapeColT_eq, ht, Option.bind_some]
  exact inter2Collapse_fix less (i12_normal less sureLook_normal _ t ht hn) h

/-- **`shapeColT` answers** where `+inter1-to-inter2` does and the `need-inter1` of the lazy need
is normal. -/
theorem shapeColT_some {laz : Lazy S} {less : Cape} (hi : (i12 less (l2i laz)).isSome)
    (hn : I1.AllN (fun s => ordNormal s = true) (l2i laz)) : (shapeColT laz less).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hi
  rw [shapeColT_eq, ht, Option.bind_some]
  exact inter2Collapse_fix_some less (i12_normal less sureLook_normal _ t ht hn)

/-- **`lazeCollapseT` answers** where `+inter1-to-inter2` does and the `need-inter1` of the
`laze` is normal. -/
theorem lazeCollapseT_some {laz : Laze S} {less : Cape} (hi : (i12 less (lazeToI1 laz)).isSome)
    (hn : I1.AllN (fun s => ordNormal s = true) (lazeToI1 laz)) : (lazeCollapseT laz less).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hi
  rw [lazeCollapseT_eq, ht, Option.bind_some]
  exact inter2Collapse_fix_some less (i12_normal less sureLook_normal _ t ht hn)

end Compiler
end Formalization
