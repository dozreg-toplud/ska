import lemmas.Ska.CompDirect
import lemmas.Ska.CompDirectMTop
import lemmas.Ska.CompDirectMGo
import lemmas.Ska.CompDirectMTailEx
import lemmas.Ska.CompDirectMTailP
import lemmas.Ska.CompDirectMMerge
import lemmas.Ska.CompDirectMCal
import lemmas.Ska.CompDirectMCalFour
import lemmas.Ska.CompDirectMTreeEx
import lemmas.Ska.CompDirectMCloseEx
import lemmas.Ska.CompNaryTop
import lemmas.Ska.CompNaryTopEx
import lemmas.Ska.CompNaryTopClose
import lemmas.Ska.CompNaryTopDirect
import lemmas.Ska.CompNaryTopSelf
import lemmas.Ska.CompNaryTopCalEx
import lemmas.Ska.CompNaryTopCal
import lemmas.Ska.CompNaryTopDN
import lemmas.Ska.CompNaryTopRec
import lemmas.Ska.CompNaryTopRecEx
import lemmas.Ska.CompNaryTopSixRClose

/-! The axioms of the theorems of track J (direct calls, `Ska/CompDirect.lean`,
README Gaps 18).  `lake build` prints them; each should be `propext`,
`Classical.choice` and `Quot.sound` at most. -/

open Formalization.SkaModel.Comp

#print axioms tailStep_bwd
#print axioms callStep_bwd
#print axioms needOrdAllocRegs_clean
#print axioms runLC_n2_direct
#print axioms fits_of_split
#print axioms split_of_holds
#print axioms runLCM_eq
#print axioms runLCM_false
#print axioms runLCM_true
#print axioms finishLUCM_eq
#print axioms finishLFC_eq_M
#print axioms finishLUCM_bellContractCallTree7
#print axioms finishLUCM_bellContractCallTreeA
#print axioms finishLUCM_bellContractTopTree
#print axioms finishLUCM_contractNC
#print axioms monoTryLoop_mono
#print axioms holdsN_frame
#print axioms monoTry_go
#print axioms monoTryLoop_ok
#print axioms runLCM_tail
#print axioms copyL_reg_bunt
#print axioms minkF_tail
#print axioms mink_tail_bwd
#print axioms tail_done
#print axioms finishLUCM_contractGB
#print axioms finishLUCM_contractTail
#print axioms finishLUCM_bellContractTail
#print axioms callR_bellContract
#print axioms RunOKLB.copyBunt
#print axioms monoTryLoop_root
#print axioms minkC7_direct
#print axioms treeX_run
#print axioms tailP_done
#print axioms finishLUCM_contractTailP
#print axioms finishLUCM_bellContractTailP
#print axioms consTail_contract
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
#print axioms callLBM_run
#print axioms LOKS.toM
#print axioms lokSM_direct
#print axioms four_doneBMd
#print axioms finishLUCM_contractFourDirect
#print axioms fourCallR_bellContract
#print axioms lokS_consHMd
#print axioms lokS_consFMd
#print axioms lokS_consSMd
#print axioms lokS_indirectFMd
#print axioms lokS_sevenFMd
#print axioms lokS_fiveMd
#print axioms five_doneBMd
#print axioms done_of_lokSFMd
#print axioms runR_cal
#print axioms runR_tailP
#print axioms callLBR_runF
#print axioms lokSR_directF
#print axioms tailR_doneF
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
#print axioms Formalization.SkaModel.table_bwd
#print axioms Formalization.SkaModel.table_closed
#print axioms Formalization.SkaModel.table_closed_zero
#print axioms closed_callTreeD
#print axioms tableOK_slot
#print axioms closed_slotCall
#print axioms closed_slotCallFour
#print axioms dt_closed_of_table
#print axioms finishTopF_genB
#print axioms finishLFC_contractGB
#print axioms finishLFC_bellContractGB
#print axioms finishLFC_contractCallTreeA
#print axioms finishLFC_bellContractCallTreeA
#print axioms tableOK_callTreeA
#print axioms closed_treeCall
#print axioms closed_treeCallFour
#print axioms closed_treeNary
#print axioms jmpN_run
#print axioms tailN_done
#print axioms finishLFC_contractTailN
#print axioms minkF_L
#print axioms tableOK_selfCall
#print axioms closed_selfCall
#print axioms callN_run
#print axioms runLC_cal
#print axioms callLBN_run
#print axioms lokS_directN
#print axioms callLBN_runF
#print axioms lokS_directNF
#print axioms tailN_doneF
#print axioms jNewLS_directN
#print axioms lokS_callTreeDN
#print axioms callTreeDN_done
#print axioms finishLFC_contractCallTreeDN
#print axioms finishLFC_bellContractCallTreeDN
#print axioms tableOK_classes
#print axioms closed_entry
#print axioms callTreeDN_walk
#print axioms callTreeD_walk
#print axioms lokSM_callTreeD
#print axioms tableOK_selfWalk
#print axioms closed_selfWalk
#print axioms tableOK_pairWalk
#print axioms closed_pairWalk
#print axioms finishLFC_contractGBW
#print axioms six_doneGBWN
#print axioms six_doneGBWM
#print axioms finishLUCM_contractGBW
#print axioms doneE_sevenC
#print axioms doneEM_sevenC
#print axioms doneEM_tailP
#print axioms tableOK_walkL
#print axioms mink_walkL
#print axioms closed_walkL
#print axioms tableOK_R
#print axioms mink_R
#print axioms closed_R
#print axioms closed_R_real
#print axioms closed_dt
