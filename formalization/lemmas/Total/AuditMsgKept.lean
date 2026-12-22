import lemmas.Total.MsgKept

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/MsgKept.lean` (track TOT, run thirteen) -/

open Formalization.SkaModel.Total

#check @Kept
#check @msgOrdKept_kept
#check @msgOrdKept_noLax
#check @shMu
#check @capeNone
#check @ShDown
#check @msgOrdKept_norm
#check @msgOrdKept_down
#check @bakeNeedOrd_norm
#check @suNu
#check @SuDown
#check @meetSure_down

#print axioms msgOrdKept_kept
#print axioms msgOrdKept_noLax
#print axioms msgOrdKept_norm
#print axioms msgOrdKept_down
#print axioms bakeNeedOrd_norm
#print axioms meetSure_down
