import proofs.Sound.Run.RunSoftGate
import proofs.Sound.Run.RunShapeMede

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE): the halves

`+soft-split` hands the halves of the need of an entry on at the parts `descend (node, pre) i` (`softMake_half`
of `RunSoftGate.lean`), the halves being those of `+split-need` (`SplitN`): a half of a `%both` goes through
`+must`, which decorates its top.  `sure-loop` of `+coerce-lazy` and `+soft-cut` go down the same way.  The
halves of a need of (ENT-SHAPE) are of (ENT-SHAPE) (`ShapeE.split`), so the pieces that `+soft-split` makes
meet `ShapeTr`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem MustN.root {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) : RootR h nh := by
  cases M with
  | both _ _ _ => exact Or.inl rfl
  | this _ => exact Or.inl rfl
  | pair p q r _ => exact Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)
  | none r _ => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)

/-- **The halves that `+split-need` gives of a need of (ENT-SHAPE)** (`SplitN` of `RunSoftGate.lean`) are of
(ENT-SHAPE) at the parts `descend (node, pre) i` that `+soft-split` names them at. -/
theorem ShapeE.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hs : ShapeE cn node e pre) (S : SplitN N e nh nt K) :
    ShapeE cn (descend (node, pre) 0).1 nh (descend (node, pre) 0).2 ∧
    ShapeE cn (descend (node, pre) 1).1 nt (descend (node, pre) 1).2 := by
  cases S with
  | pair p q => exact hs.halves (Or.inl rfl)
  | none => exact hs.halves_leaf (Or.inl rfl) _ _ (RootR.refl _) (RootR.refl _)
  | this r h t _ _ _ =>
    exact hs.halves_leaf (Or.inr ⟨r, rfl⟩) _ _ (Or.inr (Or.inl ⟨rfl, h, rfl⟩)) (Or.inr (Or.inl ⟨rfl, t, rfl⟩))
  | both r h t hr tr nh nt M1 M2 =>
    obtain ⟨a, b⟩ := hs.halves (Or.inr ⟨r, rfl⟩)
    exact ⟨a.root M1.root, b.root M2.root⟩

end Formalization.SkaModel.RunSpec
