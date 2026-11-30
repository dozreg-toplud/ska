import lemmas.Ska.CompTenLS
import lemmas.Ska.CompNaryTopSixEx

/-! The axioms of the theorems of track J (direct calls, `Ska/CompDirect.lean`,
README Gaps 18).  `lake build` prints them; each should be `propext`,
`Classical.choice` and `Quot.sound` at most. -/

open Formalization.SkaModel.Comp

#print axioms tailStep_bwd
#print axioms callStep_bwd
#print axioms needOrdAllocRegs_clean
#print axioms fits_of_split
#print axioms runLCM_eq
#print axioms runLCM_false
#print axioms runLCM_true
#print axioms finishLUCM_eq
#print axioms finishLUCM_bellContractCallTreeA
#print axioms finishLUCM_bellContractTopTree
#print axioms monoTryLoop_mono
#print axioms holdsN_frame
#print axioms monoTry_go
#print axioms monoTryLoop_ok
#print axioms minkF_tail
#print axioms mink_tail_bwd
#print axioms finishLUCM_contractGB
#print axioms RunOKLB.copyBunt
#print axioms monoTryLoop_root
#print axioms minkC7_direct
#print axioms treeX_run
#print axioms goJ_hop_par
#print axioms optStep_fwd
#print axioms optStep_bwd
#print axioms pesStep_fwd
#print axioms pesStep_bwd
#print axioms CondFresh.lower
#print axioms kerfLBM
#print axioms runOKGB_sevenLW
#print axioms monoTry_goW
#print axioms callOut_goal
#print axioms treeN_run
#print axioms runLCM_cal
#print axioms LOKS.toM
#print axioms four_doneBM
#print axioms lokS_consHM
#print axioms lokS_consFM
#print axioms lokS_consSM
#print axioms lokS_indirectFM
#print axioms lokS_sevenFM
#print axioms lokS_fiveM
#print axioms five_doneBM
#print axioms done_of_lokSFM
#print axioms callLBM_runM
#print axioms lokSM_directF
#print axioms tailP_doneM
#print axioms jNewLSM_direct
#print axioms lokSM_callTreeD
#print axioms callTreeD_done
#print axioms finishLUCM_contractCallTreeD
#print axioms finishLUCM_bellContractCallTreeD
#print axioms dt_contract
#print axioms dc_contract
#print axioms dk_contract
#print axioms dn_contract
#print axioms Formalization.SkaModel.table_fwd
#print axioms finishTopF_genB
#print axioms finishLFC_contractGB
#print axioms finishLFC_bellContractGB
#print axioms finishLFC_bellContractCallTreeA
#print axioms jmpN_run
#print axioms callN_run
#print axioms runLC_cal
#print axioms callLBN_runF
#print axioms lokS_directNF
#print axioms tailN_doneF
#print axioms jNewLS_directN
#print axioms lokS_callTreeDN
#print axioms callTreeDN_done
#print axioms finishLFC_bellContractCallTreeDN
#print axioms lokSM_callTreeD
