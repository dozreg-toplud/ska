import lemmas.Fin.FinMearHead

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The content of the frame of (BORN-MEAN), read off

Track RN1, run forty-one, 2026-12-23.  `born_law2C` (`lemmas/RunS/RunBornMean.lean`) says which mean frame the born
blocks of a deferred `%mean` push (`BornFrame`): `[%meaf bell parts]` on the hot path, `[%mean S]` on the cold one,
`S` what `+soft-cons` takes back.  Here the cold frame is read through track FIN's `cold_trap`
(`lemmas/Fin/FinMearHead.lean`): at a subject `[fol.bell t]` that fits the sock of the bell, `S` is a cell with the
formula of the bell at its head and it is `Reb` of the subject.  What is left to `FrameRel` is the side of the
table: the bell is one that `+poke` takes and its need is the need of the arm (hot), (NEED-DET) of the arm (cold:
FIN's `cold_frameRel`).

This leaf imports `lemmas/Fin` and is NOT imported by `lemmas/RunS/All.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false

/-- **The frame of (BORN-MEAN) at a subject with the arm's formula at its head**: the frame of the hot path with
the split of the subject, or a plain `%mean` frame whose trap has the arm's formula at its head and is `Reb` of
the subject. -/
theorem BornFrame.reb {bl : Bell} {subNed : Need} {sur : NeedOrd} {t : Noun} {fr : Frame}
    (h : BornFrame bl subNed sur (C bl.fol t) fr) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hfit : SkaModel.Fits bl.less (C bl.fol t)) :
    (∃ vals, split (needToOrd subNed) (C bl.fol t) = some vals ∧ fr = (Tag.meaf, C bl.toNoun (listNoun id vals))) ∨
    ∃ t', fr = (Tag.mean, C bl.fol t') ∧ Reb (needToOrd subNed) bl.less (C bl.fol t) (C bl.fol t') := by
  rcases h with h | ⟨ct, m1, S, hct, hnil, hS, rfl⟩
  · exact Or.inl h
  · obtain ⟨S', hS', ⟨t', rfl⟩, hr⟩ := QRet.cold_trap sur bl subNed m1 hct hnil hnl hnd hfit
    rw [hS] at hS'
    cases hS'
    exact Or.inr ⟨t', rfl, hr⟩

#print axioms Formalization.SkaModel.RunSpec.BornFrame.reb

end Formalization.SkaModel.RunSpec
