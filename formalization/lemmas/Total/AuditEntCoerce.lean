import lemmas.Total.EntCoerce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/EntCoerce.lean` (track TOT, run thirteen) -/

open Formalization.SkaModel.Total

#check @SameFin
#check @FinS
#check @FinS.coerceLazyLS
#check @tailStraight_of1
#print EntryRun
#check @tailStraight_ofRun
#check @tailHyp_of

#print axioms SameFin.tgt
#print axioms FinC.addOps
#print axioms NoB.kernLoop
#print axioms NoB.lookPath
#print axioms NoB.sureRequireLook
#print axioms FinS.softAsk
#print axioms FinS.sureLoopS
#print axioms FinS.coerceLazyS
#print axioms FinS.coerceLazyLS
#print axioms tailStraight_of1
#print axioms tailStraight_ofRun
#print axioms tailHyp_of
