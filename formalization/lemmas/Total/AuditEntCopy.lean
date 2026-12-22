import lemmas.Total.EntCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/EntCopy.lean` (track TOT, run thirteen). -/

open Formalization.SkaModel.Total

#check @emit_tgt
#check @finS_copyLazyLS
#check @copyLS_tgt
#check @copyLS_head
#print axioms emit_tgt
#print axioms finS_copyLazyLS
#print axioms copyLS_tgt
#print axioms tgt_lt
#print axioms copyLS_head
