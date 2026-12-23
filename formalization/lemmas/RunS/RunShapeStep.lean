import lemmas.RunS.RunSoftGate
import lemmas.RunS.RunShapeMede

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE): the halves (track RN1, thirty-third run, Fable 5.2, 2026-12-21)

`+soft-split` hands the halves of the need of an entry on at the parts `descend (node, pre) i` (`softMake_half`
of `RunSoftGate.lean`), the halves being those of `+split-need` (`SplitN`): a half of a `%both` goes through
`+must`, which decorates its top.  `sure-loop` of `+coerce-lazy` and `+soft-cut` go down the same way.  The
halves of a need of (ENT-SHAPE) are of (ENT-SHAPE) (`ShapeE.split`), so the pieces that `+soft-split` makes
meet `ShapeTr` (`softSplit_shape`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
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

/-- **The pieces of `+soft-split`** (Hoon line 5356) meet `ShapeTr`: the need of a piece is the half of the
need of the entry, at the half of the part of its label. -/
theorem softSplit_shape {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q →
      ShapeTr p e.sure.ned q b.sure.ned := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p1, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, _⟩ := softSplit_gate h hd hnl hnd hreg
  intro p hp b hb q hq cn hs
  rw [hg] at hp; cases hp
  obtain ⟨_, _, _, _, c3⟩ := mkPiece_st e3
  obtain ⟨_, _, _, f4, c4⟩ := mkPiece_st e4
  obtain ⟨S0, S1⟩ := ShapeE.split hs S
  rcases List.mem_append.1 hb with hb | hb
  · rcases c3 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have h4 := f4 g1.bo (by rw [eb]; show g1.bo ≠ g1.bo + 1; omega)
      have hq' : HoonMap.get s'.sofp g1.bo = some q := hq
      rw [h4] at hq'
      have ec' : HoonMap.get s3.sofp g1.bo = some ⟨p1.o, (descend (p1.node, p1.pre) 0).1,
          (descend (p1.node, p1.pre) 0).2⟩ := ec
      rw [ec'] at hq'; cases hq'
      exact S0
  · rcases c4 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have hq' : HoonMap.get s'.sofp s3.g.bo = some q := hq
      rw [ec] at hq'; cases hq'
      exact S1

end Formalization.SkaModel.RunSpec
