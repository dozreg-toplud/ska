import proofs.Sound.Backward.BwdBlurStand

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `ToneRel` in the place of the coarse blur: a finer function of an OUTCOME frame

The backward clause ends in "the outcome of the code is the outcome of `+mink` up to the content of mean frames"
(`blur`), and the contract asks `ToneRel`: every frame of the code's crash trace STANDS FOR the frame of `+mink`
(`FrameRel`).  The class of blurring functions has two functions, `bfT` for a frame of a trace register
and `bfO : Frame → Frame` for a frame of an OUTCOME, with the one law `bfT a = bfT b → bfO a = bfO b`.  The instance
of `BwdBlurStand.lean` takes the coarse `bfO := blurFrame`.  This file has a FINER function of an outcome frame for
the same `bfT := standT lib N`, with the class's law, whose likeness of outcome traces IS `Forall2 (FrameRel lib N)`
against a trace of the reference:

* `standO lib N f`: a frame of `+mink` that `f` stands for, chosen as a function of the SET of the frames `f`
  stands for (so two frames alike under `standT` get the same one: `standO_law`); a frame that stands for
  nothing goes to a frame with the tag `%meaf`, which no frame stands for.
* `FrameRel.back`: if `f` and a frame `(tag, d)` with a stop tag stand for a common frame, `f` stands for
  `(tag, d)` (`MackSame` is symmetric and transitive, and `MackRel` goes along it).

The finer instance of the class is the one line `BlurAt (standT lib N) (standO lib N) (Stands lib N) :=
⟨standO_law, fun _ _ _ ht h => Stands.push_stop ht h, fun _ _ h => standT_same h, fun _ _ h => Stands.tail h⟩` (the
laws `push`, `same`, `tail` speak of `bfT` and the set only), and the class's law at it concludes a likeness that gives
`ToneRel`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel

variable {lib : Lib} {N : Needs}

/-- A member of a set of frames, chosen as a function of the set; of the empty set, a frame with the tag
`%meaf`. -/
noncomputable def pickFrame (S : Frame → Prop) : Frame :=
  open Classical in if h : ∃ m, S m then Classical.choose h else (Tag.meaf, A 0)

theorem pickFrame_spec {S : Frame → Prop} (h : ∃ m, S m) : S (pickFrame S) := by
  unfold pickFrame
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **The finer function of an outcome frame**: a frame of `+mink` that `f` stands for. -/
noncomputable def standO (lib : Lib) (N : Needs) (f : Frame) : Frame := pickFrame (fun m => FrameRel lib N f m)

/-- **The class's law**: two frames alike as frames of a trace register are alike as frames of an outcome. -/
theorem standO_law (a b : Frame) (h : standT lib N a = standT lib N b) : standO lib N a = standO lib N b :=
  congrArg pickFrame (congrArg Prod.fst h)

end Formalization.SkaModel.RunSpec
