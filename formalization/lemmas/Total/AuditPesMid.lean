import lemmas.Total.DirePes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `PesGraph.lean`, `PesReg.lean`, `PesWalk.lean`, `PesMidProof.lean` and `DirePes.lean` (track TOT, run
twenty-two, task 1). -/

open Formalization.SkaModel.Total

#check @gInv_chain
#check @monoTryLoop_seg
#check @coerceSoftW_regs
#check @softCons_reg
#check @pesFold_seg
#check @gInv_fill
#check @pesMid
#check @finishOpt_of_two
#check @direAnswersT

#print axioms gInv_chain
#print axioms monoTryLoop_seg
#print axioms coerceSoftW_regs
#print axioms softCons_reg
#print axioms pesFold_seg
#print axioms gInv_fill
#print axioms pesMid
#print axioms finishOpt_of_two
#print axioms reachI_invT
#print axioms direAnswersT
