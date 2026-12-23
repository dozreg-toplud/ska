import lemmas.Ska.Contract

/-!
# Two tones of `+mink` that render alike: `FrameSame`, `ToneSame` (tracks FIN and BWD, 2026-12-23)

The contract's `ToneRel` reads the trap of a `%mean` frame of `+mink` only through `+mack` (`MackSame`,
`MackRel`: `FrameRel.meaf`, `.meac`, `.mear`).  So two outcomes of `+mink` are the same to it when their crash
traces are equal frame by frame, or differ at `%mean` frames whose traps have the same `+mack`:

* `FrameSame lib f' f`, `ToneSame lib r' r`: that relation (the text of track FIN's report, section 79.30).  It
  is an equivalence (`.symm`, `.trans`).
* `FrameRel.same_right`, `ToneRel.same_right`: what stands for a tone stands for every tone that is the same
  to it.

A neutral file (it imports the contract only): track FIN's reader of the fall and track BWD's finer (NEED-DET)
(`NeedDetS`) both state their hypothesis over `ToneSame`.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- Two frames of `+mink` that render alike: the same frame, or two `%mean` frames whose traps have the same
`+mack`. -/
inductive FrameSame (lib : Lib) : Frame → Frame → Prop where
  | refl (f : Frame) : FrameSame lib f f
  | mean {trap' trap : Noun} : MackSame lib trap' trap → FrameSame lib (Tag.mean, trap') (Tag.mean, trap)

/-- Two tones of `+mink` that render alike: the same tone, or two crashes whose traces are `FrameSame` frame by
frame. -/
inductive ToneSame (lib : Lib) : Tone → Tone → Prop where
  | refl (r : Tone) : ToneSame lib r r
  | two {t' t : Trace} : Forall2 (FrameSame lib) t' t → ToneSame lib (Tone.two t') (Tone.two t)

variable {lib : Lib}

theorem FrameSame.symm {f g : Frame} (h : FrameSame lib f g) : FrameSame lib g f := by
  cases h with
  | refl => exact FrameSame.refl _
  | mean hm => exact FrameSame.mean hm.symm

theorem FrameSame.trans {f g k : Frame} (h1 : FrameSame lib f g) (h2 : FrameSame lib g k) : FrameSame lib f k := by
  cases h1 with
  | refl => exact h2
  | mean hm =>
    cases h2 with
    | refl => exact FrameSame.mean hm
    | mean hm' => exact FrameSame.mean (hm.trans hm')

theorem Forall2.refl' {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, Forall2 R l l
  | [] => Forall2.nil
  | a :: l => Forall2.cons (h a) (Forall2.refl' h l)

theorem Forall2.symm' {α : Type} {R : α → α → Prop} (h : ∀ a b, R a b → R b a) :
    ∀ {l l' : List α}, Forall2 R l l' → Forall2 R l' l
  | _, _, Forall2.nil => Forall2.nil
  | _, _, Forall2.cons h1 h2 => Forall2.cons (h _ _ h1) (Forall2.symm' h h2)

theorem Forall2.trans' {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {U : α → γ → Prop}
    (h : ∀ a b c, R a b → S b c → U a c) :
    ∀ {l : List α} {l' : List β} {l'' : List γ}, Forall2 R l l' → Forall2 S l' l'' → Forall2 U l l''
  | _, _, _, Forall2.nil, Forall2.nil => Forall2.nil
  | _, _, _, Forall2.cons h1 h2, Forall2.cons h3 h4 => Forall2.cons (h _ _ _ h1 h3) (Forall2.trans' h h2 h4)

theorem ToneSame.symm {r r' : Tone} (h : ToneSame lib r r') : ToneSame lib r' r := by
  cases h with
  | refl => exact ToneSame.refl _
  | two hl => exact ToneSame.two (Forall2.symm' (fun _ _ => FrameSame.symm) hl)

theorem ToneSame.trans {r r' r'' : Tone} (h1 : ToneSame lib r r') (h2 : ToneSame lib r' r'') :
    ToneSame lib r r'' := by
  cases h1 with
  | refl => exact h2
  | two hl =>
    cases h2 with
    | refl => exact ToneSame.two hl
    | two hl' => exact ToneSame.two (Forall2.trans' (R := FrameSame lib) (S := FrameSame lib) (U := FrameSame lib)
      (fun _ _ _ h1 h2 => h1.trans h2) hl hl')

/-- `+mack` of a trap goes along `MackSame`. -/
theorem MackSame.mackRel {t trap n : Noun} (h : MackSame lib t trap) (h1 : MackRel lib t n) :
    MackRel lib trap n := by
  obtain ⟨h', t', h2, t2, rfl, rfl, hz, _⟩ := h
  obtain ⟨h0, t0, e, m1⟩ := h1
  cases e
  exact ⟨h2, t2, rfl, (hz n).1 m1⟩

/-- **What stands for a frame of `+mink` stands for every frame that is the same to it.** -/
theorem FrameRel.same_right {N : Needs} {fi fm' fm : Frame} (h : FrameRel lib N fi fm')
    (hs : FrameSame lib fm' fm) : FrameRel lib N fi fm := by
  cases hs with
  | refl => exact h
  | mean hm =>
    cases h with
    | same _ => exact FrameRel.mear hm
    | meaf hv hf hfol hn hsp hm' => exact FrameRel.meaf hv hf hfol hn hsp (hm'.trans hm)
    | meac hr => exact FrameRel.meac (hm.mackRel hr)
    | mear hm' => exact FrameRel.mear (hm'.trans hm)

/-- **What stands for a tone of `+mink` stands for every tone that is the same to it.** -/
theorem ToneRel.same_right {N : Needs} {ti tm' tm : Tone} (h : ToneRel lib N ti tm') (hs : ToneSame lib tm' tm) :
    ToneRel lib N ti tm := by
  cases hs with
  | refl => exact h
  | two hl =>
    cases h with
    | two hf => exact ToneRel.two (Forall2.trans' (R := FrameRel lib N) (S := FrameSame lib) (U := FrameRel lib N)
      (fun _ _ _ h1 h2 => h1.same_right h2) hf hl)

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.ToneSame.symm
#print axioms Formalization.SkaModel.ToneSame.trans
#print axioms Formalization.SkaModel.FrameRel.same_right
#print axioms Formalization.SkaModel.ToneRel.same_right
