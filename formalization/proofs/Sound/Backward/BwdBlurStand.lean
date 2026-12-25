import proofs.Sound.Backward.BwdTraceIn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The instance of the class of blurring functions at the relation of the converse

The law of the walk is stated over a class `BlurAt bfT bfO G` (two blurring functions: `bfT` for a frame of
a trace REGISTER, `bfO` for a frame of an OUTCOME; a set `G` of traces the oracle is asked at; four laws: `law`,
`push`, `same`, `tail`; `proofs/Sound/Run/Run.lean`).  This file has the function `bfT` and what the four laws need
of it.  The clause (LAW-IN) of `BwdTraceIn.lean` is the class's law
at that instance.

* `standT lib N f`: what the law may read of a frame of a trace register: THE SET OF FRAMES OF `+mink` THAT `f`
  STANDS FOR (`FrameRel lib N f ·`), and its coarse blur.  `standT_iff`.
* `standT_trace`, `standT_same`: the set `Stands lib N` does not tell apart two traces alike under `standT`.
* THE NODE FACTS that the law asks of an instance at the three kinds of a `%mean` frame, against `FrameRel` as it
  is (`proofs/Sound/Interpreter/Contract.lean`): `standT_cold` (a rebuilt trap, from `MackSame`), `standT_konst` (a constant
  `%mean`, from `MackRel`), `standT_hot` (a deferred `%mean`, from (NEED-DET) of the arm in the form "two traps
  with the same split have the same `+mack`").
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel

variable {lib : Lib} {N : Needs}

/-! ## 1. The function of a trace register, and the four laws -/

/-- What the law may read of a frame of a trace register, at the relation of the converse: the frames of `+mink`
that it stands for, and its coarse blur. -/
def standT (lib : Lib) (N : Needs) (f : Frame) : (Frame → Prop) × Frame := (fun m => FrameRel lib N f m, blurFrame f)

theorem standT_iff {f g : Frame} :
    standT lib N f = standT lib N g ↔ (∀ m, FrameRel lib N f m ↔ FrameRel lib N g m) ∧ blurFrame f = blurFrame g := by
  constructor
  · intro h
    exact ⟨fun m => by rw [show FrameRel lib N f m = FrameRel lib N g m from congrFun (congrArg Prod.fst h) m],
      congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    unfold standT
    rw [h2, show (fun m => FrameRel lib N f m) = fun m => FrameRel lib N g m from funext fun m => propext (h1 m)]

/-- Two traces alike under `standT` stand for the same traces, frame by frame. -/
theorem standT_trace : ∀ {t t' : Trace}, t.map (standT lib N) = t'.map (standT lib N) →
    Forall2 (fun f g => ∀ m, FrameRel lib N f m ↔ FrameRel lib N g m) t t'
  | [], [], _ => Forall2.nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: t, b :: t', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact Forall2.cons (standT_iff.1 h.1).1 (standT_trace h.2)

/-- **Law `same`**: the set of the traces that stand does not tell apart two traces alike under `standT`. -/
theorem standT_same {t t' : Trace} (h : t.map (standT lib N) = t'.map (standT lib N)) :
    Stands lib N t ↔ Stands lib N t' :=
  Stands.of_same (standT_trace h)

/-! ## 3. The node facts at this instance -/

theorem bF_mean (d : Noun) : blurFrame (Tag.mean, d) = (Tag.mean, A 0) := by simp [blurFrame]
theorem bF_meaf (d : Noun) : blurFrame (Tag.meaf, d) = (Tag.mean, A 0) := by simp [blurFrame]
theorem bF_meac (d : Noun) : blurFrame (Tag.meac, d) = (Tag.mean, A 0) := by simp [blurFrame]

/-- **The cold kind**: a plain `%mean` frame with a rebuilt trap, from `MackSame`. -/
theorem standT_cold {t' t : Noun} (h : MackSame lib t' t) : standT lib N (Tag.mean, t') = standT lib N (Tag.mean, t) := by
  refine standT_iff.2 ⟨fun m => ⟨fun hm => ?_, fun hm => ?_⟩, by rw [bF_mean, bF_mean]⟩
  · cases hm with
    | same _ => exact FrameRel.mear h.symm
    | mear hm => exact FrameRel.mear (h.symm.trans hm)
  · cases hm with
    | same _ => exact FrameRel.mear h
    | mear hm => exact FrameRel.mear (h.trans hm)

theorem MackSame.ofRel' {t trap n : Noun} (h1 : MackRel lib t n) (h2 : MackRel lib trap n) :
    MackSame lib t trap := by
  obtain ⟨h, t0, rfl, m1⟩ := h1
  obtain ⟨h', t0', rfl, m2⟩ := h2
  refine ⟨h, t0, h', t0', rfl, rfl, fun n' => ⟨fun m => ?_, fun m => ?_⟩, ⟨fun _ => ⟨_, m2⟩, fun _ => ⟨_, m1⟩⟩⟩
  · cases Mink.det m m1; exact m2
  · cases Mink.det m m2; exact m1

theorem MackSame.rel' {t trap n : Noun} (h : MackSame lib t trap) (h1 : MackRel lib t n) : MackRel lib trap n := by
  obtain ⟨h', t', h2, t2, rfl, rfl, hz, _⟩ := h
  obtain ⟨h0, t0, e, m1⟩ := h1
  cases e
  exact ⟨h2, t2, rfl, (hz n).1 m1⟩

/-- **The constant kind**, from `MackRel`. -/
theorem standT_konst {n t : Noun} (h : MackRel lib t n) : standT lib N (Tag.meac, n) = standT lib N (Tag.mean, t) := by
  refine standT_iff.2 ⟨fun m => ⟨fun hm => ?_, fun hm => ?_⟩, by rw [bF_mean, bF_meac]⟩
  · cases hm with
    | same ht => exact absurd ht (by decide)
    | meac hm => exact FrameRel.mear (MackSame.ofRel' h hm)
  · cases hm with
    | same _ => exact FrameRel.meac h
    | mear hm => exact FrameRel.meac (MackSame.rel' hm h)

/-- **The hot kind**, from (NEED-DET) of the arm: two traps that fit the bell, have its formula as their head and
the same split have the same `+mack`. -/
theorem standT_hot {a : Bell} {vals : List Noun} {h t : Noun} {nd : NeedOrd}
    (hv : Bell.ofNoun? a.toNoun = some a) (hf : SkaModel.Fits a.less (C h t)) (hfol : a.fol = h)
    (hn : N a false = some nd) (hs : split nd (C h t) = some vals)
    (hdet : ∀ (h' t' : Noun) (vals' : List Noun), SkaModel.Fits a.less (C h' t') → a.fol = h' →
      split nd (C h' t') = some vals' → listNoun id vals' = listNoun id vals → MackSame lib (C h t) (C h' t')) :
    standT lib N (Tag.meaf, C a.toNoun (listNoun id vals)) = standT lib N (Tag.mean, C h t) := by
  have self : MackSame lib (C h t) (C h t) := ⟨_, _, _, _, rfl, rfl, fun _ => Iff.rfl, Iff.rfl⟩
  refine standT_iff.2 ⟨fun m => ⟨fun hm => ?_, fun hm => ?_⟩, by rw [bF_mean, bF_meaf]⟩
  · generalize hx : (Tag.meaf, C a.toNoun (listNoun id vals)) = x at hm
    cases hm with
    | same ht =>
      have e : (Tag.meaf : Nat) = _ := congrArg Prod.fst hx
      simp only at e
      subst e
      exact absurd ht (by decide)
    | @meaf a' vals' h' t' trap' nd' hv' hf' hfol' hn' hs' hm' =>
      have e1 := congrArg Prod.snd hx
      simp only at e1
      injection e1 with ea el
      have eb : a' = a := by
        have h1 := hv'
        rw [← ea, hv] at h1
        exact (Option.some.inj h1).symm
      subst eb
      rw [hn] at hn'
      cases hn'
      exact FrameRel.mear ((hdet _ _ _ hf' hfol' hs' el.symm).trans hm')
    | meac _ => exact absurd (show (Tag.meaf : Nat) = Tag.meac from congrArg Prod.fst hx) (by decide)
    | mear _ => exact absurd (show (Tag.meaf : Nat) = Tag.mean from congrArg Prod.fst hx) (by decide)
  · cases hm with
    | same _ => exact FrameRel.meaf hv hf hfol hn hs self
    | mear hm => exact FrameRel.meaf hv hf hfol hn hs hm

end Formalization.SkaModel.RunSpec
