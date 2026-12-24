import lemmas.Bwd.BwdBlurStand

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `ToneRel` in the place of the coarse blur: a finer function of an OUTCOME frame (track BWD, run five)

The backward clause of this track ends in "the outcome of the code is the outcome of `+mink` up to the content
of mean frames" (`blur`), and the contract asks `ToneRel`: every frame of the code's crash trace STANDS FOR the
frame of `+mink` (`FrameRel`).  The class of blurring functions (RN1's spread) has two functions, `bfT` for a
frame of a trace register and `bfO : Frame → Frame` for a frame of an OUTCOME, with the one law `bfT a = bfT b →
bfO a = bfO b`.  The instance of `BwdBlurStand.lean` takes the coarse `bfO := blurFrame`.  This file has a FINER
function of an outcome frame for the same `bfT := standT lib N`, with the class's law, whose likeness of outcome
traces IS `Forall2 (FrameRel lib N)` against a trace of the reference:

* `standO lib N f`: a frame of `+mink` that `f` stands for, chosen as a function of the SET of the frames `f`
  stands for (so two frames alike under `standT` get the same one: `standO_law`); a frame that stands for
  nothing goes to a frame with the tag `%meaf`, which no frame stands for (`FrameRel.target_tag`).
* `FrameRel.back`: if `f` and a frame `(tag, d)` with a stop tag stand for a common frame, `f` stands for
  `(tag, d)` (`MackSame` is symmetric and transitive, and `MackRel` goes along it).
* **`standO_readoff`**, **`standO_readoffT`**: a frame (a trace) alike under `standO` to a frame (a trace) with
  stop tags stands for it.  The frames of a trace of `+mink` have stop tags.

After the spread the finer instance is the one line `BlurAt (standT lib N) (standO lib N) (Stands lib N) :=
⟨standO_law, fun _ _ _ ht h => Stands.push_stop ht h, fun _ _ h => standT_same h, fun _ _ h => Stands.tail h⟩`
(the laws `push`, `same`, `tail` speak of `bfT` and the set only), and the class's law at it concludes the
likeness that `standO_readoffT` turns into `ToneRel`.  NOT CHECKED against the class as the spread states it (it
is not in the tree): whether a clause of the oracle or of the answers names `bfO` beyond the law (the report,
section 18.5).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel

variable {lib : Lib} {N : Needs}

/-- The frame a frame stands for has a stop tag or the tag `%mean`: never `%meaf`. -/
theorem FrameRel.target_tag {f e : Frame} (h : FrameRel lib N f e) : e.1 ≠ Tag.meaf := by
  cases h with
  | same hs => intro e'; simp only at e'; rw [e'] at hs; exact absurd hs (by decide)
  | meaf _ _ _ _ _ _ => show Tag.mean ≠ Tag.meaf; decide
  | meac _ => show Tag.mean ≠ Tag.meaf; decide
  | mear _ => show Tag.mean ≠ Tag.meaf; decide

/-- **Back along a common frame**: if `f` and a frame with a stop tag stand for the same frame, `f` stands for
that frame. -/
theorem FrameRel.back {f e : Frame} {tag : Nat} {d : Noun} (hs : stopTag tag = true)
    (h1 : FrameRel lib N f e) (h2 : FrameRel lib N (tag, d) e) : FrameRel lib N f (tag, d) := by
  cases h2 with
  | same _ => exact h1
  | meaf _ _ _ _ _ _ => exact absurd hs (by decide)
  | meac _ => exact absurd hs (by decide)
  | mear hm =>
    cases h1 with
    | same _ => exact FrameRel.mear hm.symm
    | meaf hv hf hfol hn hsp hm' => exact FrameRel.meaf hv hf hfol hn hsp (hm'.trans hm.symm)
    | meac hr => exact FrameRel.meac (MackSame.rel' hm.symm hr)
    | mear hm' => exact FrameRel.mear (hm'.trans hm.symm)

/-- A member of a set of frames, chosen as a function of the set; of the empty set, a frame with the tag
`%meaf`. -/
noncomputable def pickFrame (S : Frame → Prop) : Frame :=
  open Classical in if h : ∃ m, S m then Classical.choose h else (Tag.meaf, A 0)

theorem pickFrame_spec {S : Frame → Prop} (h : ∃ m, S m) : S (pickFrame S) := by
  unfold pickFrame
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem pickFrame_none {S : Frame → Prop} (h : ¬ ∃ m, S m) : pickFrame S = (Tag.meaf, A 0) := by
  unfold pickFrame
  rw [dif_neg h]

/-- **The finer function of an outcome frame**: a frame of `+mink` that `f` stands for. -/
noncomputable def standO (lib : Lib) (N : Needs) (f : Frame) : Frame := pickFrame (fun m => FrameRel lib N f m)

/-- **The class's law**: two frames alike as frames of a trace register are alike as frames of an outcome. -/
theorem standO_law (a b : Frame) (h : standT lib N a = standT lib N b) : standO lib N a = standO lib N b :=
  congrArg pickFrame (congrArg Prod.fst h)

/-- **The read-off**: a frame alike, as a frame of an outcome, to a frame with a stop tag stands for it. -/
theorem standO_readoff {f : Frame} {tag : Nat} {d : Noun} (hs : stopTag tag = true)
    (h : standO lib N f = standO lib N (tag, d)) : FrameRel lib N f (tag, d) := by
  have h0 : ∃ m, FrameRel lib N (tag, d) m := ⟨_, FrameRel.same hs⟩
  have he : FrameRel lib N (tag, d) (standO lib N (tag, d)) := pickFrame_spec h0
  by_cases hf : ∃ m, FrameRel lib N f m
  · have hfe : FrameRel lib N f (standO lib N f) := pickFrame_spec hf
    rw [h] at hfe
    exact FrameRel.back hs hfe he
  · have e : standO lib N f = (Tag.meaf, A 0) := pickFrame_none hf
    rw [← h, e] at he
    exact absurd rfl (FrameRel.target_tag he)

/-- **The read-off on traces**: a trace alike under `standO` to a trace whose frames have stop tags stands for
it, frame by frame.  This is the premise `Forall2 (FrameRel lib N)` of `ToneRel.two`. -/
theorem standO_readoffT : ∀ {t t' : Trace}, t.map (standO lib N) = t'.map (standO lib N) →
    (∀ f ∈ t', stopTag f.1 = true) → Forall2 (FrameRel lib N) t t'
  | [], [], _, _ => Forall2.nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: t, (tag, d) :: t', h, hs => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact Forall2.cons (standO_readoff (hs (tag, d) List.mem_cons_self) h.1)
      (standO_readoffT h.2 (fun f hf => hs f (List.mem_cons_of_mem _ hf)))

/-- **`ToneRel` from the likeness of two tones under `standO`**: products and blocks equal, crash traces alike
under `standO`, the frames of the second with stop tags. -/
theorem toneRel_of_standO {ton r : Tone}
    (h : match ton, r with
      | Tone.two t, Tone.two t' => t.map (standO lib N) = t'.map (standO lib N) ∧ ∀ f ∈ t', stopTag f.1 = true
      | a, b => a = b ∧ ∀ t, a ≠ Tone.two t) : ToneRel lib N ton r := by
  cases ton with
  | zero p => cases r <;> first | (obtain ⟨e, _⟩ := h; cases e; exact ToneRel.zero p) | (obtain ⟨e, _⟩ := h; cases e)
  | one p => cases r <;> first | (obtain ⟨e, _⟩ := h; cases e; exact ToneRel.one p) | (obtain ⟨e, _⟩ := h; cases e)
  | two t =>
    cases r with
    | zero p => obtain ⟨e, _⟩ := h; cases e
    | one p => obtain ⟨e, _⟩ := h; cases e
    | two t' => exact ToneRel.two (standO_readoffT h.1 h.2)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.FrameRel.back
#print axioms Formalization.SkaModel.RunSpec.standO_law
#print axioms Formalization.SkaModel.RunSpec.standO_readoff
#print axioms Formalization.SkaModel.RunSpec.standO_readoffT
#print axioms Formalization.SkaModel.RunSpec.toneRel_of_standO
