import lemmas.Compiler.CompRunDirect
import lemmas.Compiler.CompRunDirectC
import lemmas.Compiler.CompRunDirectP
import lemmas.Compiler.CompRunDirectS
import lemmas.Compiler.CompRunDirectMono
import lemmas.Compiler.CompRunDirectMonoL
import lemmas.Compiler.CompRunDirectMonoB
import lemmas.Compiler.CompRunDirectMonoP
import lemmas.Compiler.CompRunDirectMonoC
import lemmas.Compiler.CompRunRClass
import lemmas.Compiler.CompUnaryDir
import lemmas.Compiler.CompUnaryDirT
import lemmas.Compiler.CompSofPush
import lemmas.Compiler.CompSofArms
import lemmas.Compiler.CompCalleeComp
import lemmas.Compiler.CompSofCode
import lemmas.Compiler.CompCalleeCompOne
import lemmas.Compiler.CompSccOfOneGate
import lemmas.Compiler.CompSccOfAny
import lemmas.Compiler.CompRunSoftDefs
import lemmas.Compiler.CompRunSoftCall
import lemmas.Compiler.CompRunSoftChain

/-! The axioms of the link of the direct call of `%2` (README Gaps 19). -/

open Formalization.Compiler

#print axioms crd_eq
#print axioms crd_pure
#print axioms crd_test
#print axioms crd_drop
#print axioms comp_run_n2_drop
#print axioms res_n2_drop
#print axioms made_gate
#print axioms crdk_eq
#print axioms crd_ctail
#print axioms crd_blk_done
#print axioms crd_blk_next
#print axioms crd_from7
#print axioms crd_head6
#print axioms crd_test_all
#print axioms crd_model_call
#print axioms crd_call_body
#print axioms comp_run_n2_call
#print axioms km_crdBlockM
#print axioms linv_need
#print axioms crd_goals
#print axioms crd_hpq
#print axioms res_n2_call
#print axioms comp_run_n2_callM
#print axioms csu_bat
#print axioms sureNoun_of_map
#print axioms csu_gate
#print axioms ccc_bat
#print axioms ccc_nary
#print axioms cne_bat
#print axioms cne_read
#print axioms callNoun_of_r
#print axioms comp_run_n2_callR
#print axioms mtc_gb
#print axioms mtc_at
#print axioms mtc_none
#print axioms mtc_this
#print axioms mtc_loop_eq
#print axioms mtcPA_0
#print axioms mtcPA_1
#print axioms mtcPA_2
#print axioms mtcPA_2n
#print axioms mtcPA_3
#print axioms mtcPA_3n
#print axioms mtcPA_4
#print axioms mtcPA_L
#print axioms mtcBO_0
#print axioms mtcBO_1
#print axioms mtcBO_2
#print axioms mtcBO_2n
#print axioms mtcBO_3
#print axioms mtcBO_3n
#print axioms mtcBO_4
#print axioms mtcBO_L
#print axioms mtc_disp_pair
#print axioms mtc_disp_both
#print axioms mtc_pair
#print axioms mtc_both
#print axioms mtc_loop
#print axioms mtc_gate
#print axioms monoBlocks_eq
#print axioms crd_blkM_done
#print axioms crNM_eq
#print axioms crNM_0
#print axioms crNM_1
#print axioms crNM_2
#print axioms crNM_3
#print axioms crNM_4
#print axioms crNM_5
#print axioms crNM_6
#print axioms crNM_L
#print axioms crd7_nm
#print axioms crd_blkM_next
#print axioms mtc_arm
#print axioms crd_7to9M
#print axioms crd_cnfR
#print axioms crd_ctailR
#print axioms crd_from7M
#print axioms crd_head6M
#print axioms crd_model_callM
#print axioms crd_callM
#print axioms callLM_true_direct
#print axioms km_monoTryLoop
#print axioms km_crdBlockMM
#print axioms km_monoBlocks
#print axioms crdBlockMM_sub
#print axioms monoBlocks_sub
#print axioms ginv_noar
#print axioms crd_goalsM
#print axioms runLCM_n2_direct
#print axioms crd_model_n2M
#print axioms comp_run_n2_callMono
#print axioms crd_fq_resR
#print axioms crd_hpqM
#print axioms res_n2_callMono
#print axioms comp_run_n2_callMM
#print axioms crd_nfR
#print axioms crd_dropR
#print axioms crd_model_dropM
#print axioms comp_run_n2_dropMono
#print axioms res_n2_dropMono
#print axioms comp_run_n2_directMM
#print axioms res_n2_directMono
#print axioms noDirect_of_nd
#print axioms partLM_of_partL
#print axioms comp_run_n2_directML
#print axioms res_n2_directML
#print axioms partL_six
#print axioms comp_run_n2_direct_six
#print axioms res_n2_direct_six

/-! The run link at `mono` `&` with direct calls inside (`CompRunR*.lean`). -/

#print axioms Formalization.Compiler.crx_iff_mm
#print axioms Formalization.Compiler.crx_of_runLC
#print axioms Formalization.Compiler.pastAt_nd
#print axioms Formalization.Compiler.partR_of_partL
#print axioms Formalization.Compiler.partLM_of_partR
#print axioms Formalization.Compiler.runLCM_n2_none
#print axioms Formalization.Compiler.runLCM_cons_done
#print axioms Formalization.Compiler.res_consR
#print axioms Formalization.Compiler.res_n2R
#print axioms Formalization.Compiler.res_n3R
#print axioms Formalization.Compiler.res_n4R
#print axioms Formalization.Compiler.res_n5R
#print axioms Formalization.Compiler.res_n7R
#print axioms Formalization.Compiler.res_n10R
#print axioms Formalization.Compiler.comp_run_n3LR
#print axioms Formalization.Compiler.comp_run_n4LR
#print axioms Formalization.Compiler.comp_run_n7CR
#print axioms Formalization.Compiler.comp_run_consLR
#print axioms Formalization.Compiler.comp_run_n5LR
#print axioms Formalization.Compiler.comp_run_n2LR
#print axioms Formalization.Compiler.comp_run_n10LR
#print axioms Formalization.Compiler.hd_gateR
#print axioms Formalization.Compiler.comp_pastR
#print axioms Formalization.Compiler.hinted_code
#print axioms Formalization.Compiler.pastAt_code
#print axioms Formalization.Compiler.callCode_of_dir
#print axioms Formalization.Compiler.resR_of_res
#print axioms Formalization.Compiler.comp_run_dir
#print axioms Formalization.Compiler.comp_run_dirMM
#print axioms Formalization.Compiler.res_dir
#print axioms Formalization.Compiler.pastAt_nd
#print axioms Formalization.Compiler.comp_past_forkR
#print axioms Formalization.Compiler.cr6s_pR
#print axioms Formalization.Compiler.cr6s_lyn_dpR
#print axioms Formalization.Compiler.comp_run_n6_dpR
#print axioms Formalization.Compiler.res_n6_dpR
#print axioms Formalization.Compiler.comp_run_n6_nfR
#print axioms Formalization.Compiler.res_n6_nfR
#print axioms Formalization.Compiler.comp_run_n6_kR
#print axioms Formalization.Compiler.res_n6_kR
#print axioms Formalization.Compiler.cr6f_pR
#print axioms Formalization.Compiler.comp_run_n6_fR
#print axioms Formalization.Compiler.res_n6_fR
#print axioms Formalization.Compiler.comp_run_n6_lR
#print axioms Formalization.Compiler.res_n6_lR
#print axioms Formalization.Compiler.comp_run_n6_l_twR
#print axioms Formalization.Compiler.res_n6_l_twR
#print axioms Formalization.Compiler.comp_run_n6_neR
#print axioms Formalization.Compiler.comp_run_n6_nlR
#print axioms Formalization.Compiler.comp_run_n6_nextR
#print axioms Formalization.Compiler.res_n6_nextR
#print axioms Formalization.Compiler.comp_run_n6_allR
#print axioms Formalization.Compiler.res_n6_allR
#print axioms Formalization.Compiler.pastForkAt_code
#print axioms Formalization.Compiler.sixR_of
#print axioms Formalization.Compiler.noAx0_of_dir
#print axioms Formalization.Compiler.callNounM_of_r
#print axioms Formalization.Compiler.callOk_of_r
#print axioms Formalization.Compiler.cu_trap_dir
#print axioms Formalization.Compiler.cu_gate_dir
#print axioms Formalization.Compiler.codePure_of
#print axioms Formalization.Compiler.callOk_of_s
#print axioms Formalization.Compiler.dirCalls_of_s
#print axioms Formalization.Compiler.cu_gate_dir_s
#print axioms Formalization.Compiler.dirCallsS_of
#print axioms Formalization.Compiler.needRead_of_scc
#print axioms Formalization.Compiler.cu_gate_dir_csi
#print axioms Formalization.Compiler.snd_gate
#print axioms Formalization.Compiler.sof_push
#print axioms Formalization.Compiler.callCode_of_bells
#print axioms Formalization.Compiler.sofAll_of_arms
#print axioms Formalization.Compiler.cu_gate_dir_arms
#print axioms Formalization.Compiler.soundFarRet_triv
#print axioms Formalization.Compiler.needSoftRet_triv
#print axioms Formalization.Compiler.sofArms_triv
#print axioms Formalization.Compiler.cu_gate_dir_this
#print axioms Formalization.SkaModel.Comp.needOrdEdit_some
#print axioms Formalization.SkaModel.Comp.soundFar_some
#print axioms Formalization.SkaModel.Comp.needSoft_some
#print axioms Formalization.Compiler.noe_gate
#print axioms Formalization.Compiler.noe_gateK
#print axioms Formalization.Compiler.sf_at
#print axioms Formalization.Compiler.sf_gate
#print axioms Formalization.Compiler.cellsure_gate
#print axioms Formalization.Compiler.ns_gate
#print axioms Formalization.Compiler.codeNomms_nommOf
#print axioms Formalization.Compiler.sfTable_of
#print axioms Formalization.Compiler.soundFarRet_of
#print axioms Formalization.Compiler.needSoftRet_of
#print axioms Formalization.Compiler.sofArms_code
#print axioms Formalization.Compiler.cu_gate_dir_code
#print axioms Formalization.Compiler.ccc_big
#print axioms Formalization.Compiler.ccc_miss
#print axioms Formalization.Compiler.cne_step
#print axioms Formalization.Compiler.crd_head6MT
#print axioms Formalization.Compiler.callNounMT_of
#print axioms Formalization.Compiler.crxt_of_x
#print axioms Formalization.Compiler.crx_of_xt_eq
#print axioms Formalization.Compiler.crd_call_shift
#print axioms Formalization.Compiler.comp_run_n2_callMonoT
#print axioms Formalization.Compiler.comp_run_n2_callXT
#print axioms Formalization.Compiler.nommOf_eq
#print axioms Formalization.Compiler.sfTable_code
#print axioms Formalization.Compiler.sofBell_code
#print axioms Formalization.Compiler.cu_gate_dir_ana
#print axioms Formalization.Compiler.needRead_ext
#print axioms Formalization.Compiler.sureHit_ext
#print axioms Formalization.Compiler.ext_trans
#print axioms Formalization.Compiler.xt_trans
#print axioms Formalization.Compiler.comp_run_n3LRT
#print axioms Formalization.Compiler.comp_run_n4LRT
#print axioms Formalization.Compiler.comp_run_consLRT
#print axioms Formalization.Compiler.comp_run_n5LRT
#print axioms Formalization.Compiler.comp_run_n2LRT
#print axioms Formalization.Compiler.comp_run_n10LRT
#print axioms Formalization.Compiler.cr6s_s01T
#print axioms Formalization.Compiler.cr6f_s03T
#print axioms Formalization.Compiler.cr6l_eqT
#print axioms Formalization.Compiler.comp_run_n6_allRT
#print axioms Formalization.Compiler.comp_run_n7T
#print axioms Formalization.Compiler.comp_run_n2_directXT
#print axioms Formalization.Compiler.dirCallsT_of
#print axioms Formalization.Compiler.comp_run_dirT
#print axioms Formalization.Compiler.comp_run_dirXT
#print axioms Formalization.Compiler.res_dirT
#print axioms Formalization.Compiler.cu_trap_dirT
#print axioms Formalization.Compiler.cu_gate_dirT
#print axioms Formalization.Compiler.cu_gate_dirExt
#print axioms Formalization.Compiler.cu_gate_dir_of_T
#print axioms Formalization.Compiler.crd_ctailRT
#print axioms Formalization.Compiler.crd_dropRT
#print axioms Formalization.Compiler.crd_callMT
#print axioms Formalization.Compiler.comp_run_n2_callMonoTT
#print axioms Formalization.Compiler.comp_run_n2_dropMonoT
#print axioms Formalization.Compiler.comp_run_n2_directXTT
#print axioms Formalization.Compiler.dirCallsT_nested
#print axioms Formalization.Compiler.sureNoun_ext
#print axioms Formalization.Compiler.callOkT_of_E
#print axioms Formalization.Compiler.dirCallsT_of_E
#print axioms Formalization.Compiler.cu_gate_dirE
#print axioms Formalization.Compiler.cu_gate_dirE_csi
#print axioms Formalization.Compiler.ccc_csi_eq
#print axioms Formalization.Compiler.cccMiss_one
#print axioms Formalization.Compiler.mapSub_put
#print axioms Formalization.Compiler.ext_one
#print axioms Formalization.Compiler.sccBat_hitN
#print axioms Formalization.Compiler.sccCore_compK
#print axioms Formalization.Compiler.ccc_scc_hit
#print axioms Formalization.Compiler.cccMiss_hit_one
#print axioms Formalization.Compiler.getF_put_self
#print axioms Formalization.Compiler.getF_put_other
#print axioms Formalization.Compiler.getF_put_cases
#print axioms Formalization.Compiler.compOne_of_final
#print axioms Formalization.Compiler.calleeCompiled_one
#print axioms Formalization.Compiler.callAt_one
#print axioms Formalization.Compiler.cu_gate_dir_one
#print axioms Formalization.Compiler.cu_gate_dir_one_call
#print axioms Formalization.Compiler.members_miss
#print axioms Formalization.Compiler.sccClosed_put
#print axioms Formalization.Compiler.compileSccIn_sure_some
#print axioms Formalization.Compiler.calleeCompiled_of_P
#print axioms Formalization.Compiler.calleeCompiled_scc
#print axioms Formalization.Compiler.calleeCompiled_oneK
#print axioms Formalization.Compiler.calleeCompiledP_rank
#print axioms Formalization.Compiler.callAt_any
#print axioms Formalization.Compiler.envP_agree
#print axioms Formalization.Compiler.cu_gate_dir_scc
#print axioms Formalization.Compiler.comp_soft_new
#print axioms Formalization.Compiler.comp_soft_bond
#print axioms Formalization.Compiler.comp_run_n7TS
#print axioms Formalization.Compiler.extS_trans
#print axioms Formalization.Compiler.yOkS_ext
#print axioms Formalization.Compiler.agreeIP_iff
#print axioms Formalization.Compiler.callLS_soft_tail
#print axioms Formalization.Compiler.crn_hasS
#print axioms Formalization.Compiler.crd_blk_doneS
#print axioms Formalization.Compiler.crd_from7NTS
#print axioms Formalization.Compiler.crd_callNTS
#print axioms Formalization.Compiler.callLS_soft_tailK
#print axioms Formalization.Compiler.comp_run_n2_softNT
#print axioms Formalization.Compiler.comp_run_n0A
#print axioms Formalization.Compiler.comp_run_n1A
#print axioms Formalization.Compiler.comp_run_n2_softPart
#print axioms Formalization.Compiler.crd_ctailRTQ
#print axioms Formalization.Compiler.sof_push_val
#print axioms Formalization.Compiler.sofRetS_of
#print axioms Formalization.Compiler.callNounS_of_read
#print axioms Formalization.Compiler.softBond_spec
#print axioms Formalization.Compiler.walkP_softBond
#print axioms Formalization.Compiler.copyH_softTail
#print axioms Formalization.Compiler.comp_run_n2_softTailR
#print axioms Formalization.Compiler.softBlkS_has
#print axioms Formalization.Compiler.callLS_tailK
#print axioms Formalization.Compiler.crd_blk_nextS
#print axioms Formalization.Compiler.crd_blkS
#print axioms Formalization.Compiler.softBlkS_keep
#print axioms Formalization.Compiler.md_loop
#print axioms Formalization.Compiler.md_gate
#print axioms Formalization.Compiler.comp_mede_walk
#print axioms Formalization.Compiler.comp_mede_all
#print axioms Formalization.Compiler.comp_run_n1_nextF
#print axioms Formalization.Compiler.comp_run_consLRTQ
#print axioms Formalization.Compiler.comp_run_n10LRTQ
#print axioms Formalization.Compiler.runLCS_lift
#print axioms Formalization.Compiler.crxts_of_q
#print axioms Formalization.Compiler.comp_run_n7TQ
#print axioms Formalization.Compiler.comp_run_softFreeQ
#print axioms Formalization.Compiler.crxts_softFree
#print axioms Formalization.Compiler.yOkQ_of_S
#print axioms Formalization.Compiler.comp_run_softChain
-- track K31 (F7): the soft tail call through the callee's ring
#check @Formalization.Compiler.softCallOk_of_noRing
#check @Formalization.Compiler.softCallOk_of_step
#check @Formalization.Compiler.softCallOk_of_stepK
#check @Formalization.Compiler.KeyStep
#check @Formalization.Compiler.SoftCallOk
#print axioms Formalization.Compiler.softCallOk_of_noRing
#print axioms Formalization.Compiler.softCallOk_of_step
#print axioms Formalization.Compiler.softCallOk_of_stepK
#print axioms Formalization.Compiler.softCallOk_of_read
#print axioms Formalization.Compiler.comp_run_softChain
#check @Formalization.Compiler.comp_run_n2_softDrop
#print axioms Formalization.Compiler.comp_run_n2_softDrop
-- track K34: the direct call `[%2 [%0 1] [%1 f] [~ b ~]]` soft or not (`sof` a parameter of the chain)
#check @Formalization.Compiler.softArgS
#check @Formalization.Compiler.softArgS_soft
#check @Formalization.Compiler.softArgS_hard
#check @Formalization.Compiler.softArgS_spec
#check @Formalization.Compiler.walkP_softArg
#check @Formalization.Compiler.softBlkS
#check @Formalization.Compiler.softBlkS_done
#check @Formalization.Compiler.softBlkS_has
#check @Formalization.Compiler.softBlkS_keep
#check @Formalization.Compiler.SoftPre
#check @Formalization.Compiler.SofRetS
#check @Formalization.Compiler.SoftCallOk
#check @Formalization.Compiler.crd_blk_doneS
#check @Formalization.Compiler.crd_blk_nextS
#check @Formalization.Compiler.crd_blkS
#check @Formalization.Compiler.crd_from7NTS
#check @Formalization.Compiler.crd_callNTS
#check @Formalization.Compiler.callLS_soft_tailK
#check @Formalization.Compiler.copyH_softTail
#check @Formalization.Compiler.comp_run_n2_softNT
#check @Formalization.Compiler.comp_run_n2_softPart
#check @Formalization.Compiler.linkS_callTail
#check @Formalization.Compiler.softPre_inv
#check @Formalization.Compiler.comp_run_n2_softTailR
#check @Formalization.Compiler.softCallOk_of_step
#print axioms Formalization.Compiler.softArgS_soft
#print axioms Formalization.Compiler.softArgS_hard
#print axioms Formalization.Compiler.softArgS_spec
#print axioms Formalization.Compiler.walkP_softArg
#print axioms Formalization.Compiler.crd_blk_doneS
#print axioms Formalization.Compiler.crd_blk_nextS
#print axioms Formalization.Compiler.crd_blkS
#print axioms Formalization.Compiler.crd_from7NTS
#print axioms Formalization.Compiler.callLS_soft_tailK
#print axioms Formalization.Compiler.copyH_softTail
#print axioms Formalization.Compiler.comp_run_n2_softTailR
#print axioms Formalization.Compiler.softCallOk_of_step
