import lemmas.Total.ColLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/ColLook.lean` (track TOT, run eight, 2026-12-20): each is on propext, Classical.choice, Quot.sound or fewer. -/

open Formalization.SkaModel.Total

#print axioms inO_mono
#print axioms leO_sureLook_self
#print axioms inO_sureLook
#print axioms leO_sureLook
#print axioms laxOn_sureLook
#print axioms leO_lookFold
#print axioms cover_of
#check @leO_sureLook
#check @cover_of
