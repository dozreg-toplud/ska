import proofs.Sound.Run.RunSoftInto
import proofs.Sound.Run.RunShapeStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE): the pieces of `+soft-into`

`+soft-into` makes of an entry at a soft label: the piece of the new part, at the place down
the halves along the way to the axis (`wayPl`), with the need that `+into-need` gives the new part; one piece
for every sibling of the way, asked of the whole edited noun with the need at its axis (`+need-from`), at the
place of the sibling with the prefix grown by its axis; and a piece for the looks of the edited noun, at no
node.  Every step of the way is a step of `+split-need` (`IntoN`), so each piece meets `ShapeTr`: the halves by `ShapeE.split`, the growth of the prefix by `ShapeE.from`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A piece of a run of `+soft-make`s that has an entry asks something. -/
theorem Mk.nonempty {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    ∀ x ∈ L, ∀ b ∈ x.2.2, sureEmpty x.2.1 = false := by
  induction h with
  | nil s => intro x hx; cases hx
  | @cons s s1 s2 d sur b L hm _ ih =>
    intro x hx b' hb'
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold mkPiece at hm
      by_cases he : sureEmpty sur = true
      · rw [ite_eq_left he] at hm
        cases hm
        cases hb'
      · exact Bool.eq_false_iff.2 he
    · exact ih x hx b' hb'

/-- `+into-need` at the axis 1 changes nothing. -/
theorem IntoN.stop_nd {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole}
    (I : IntoN N M axe ned nd sibs K) (h : axe ≤ 1) : nd = ned ∧ sibs = [] := by
  cases I with
  | stop _ _ _ _ => exact ⟨rfl, rfl⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ h2 _ _ _ _ _ _ _ _ => omega

end Formalization.SkaModel.RunSpec
