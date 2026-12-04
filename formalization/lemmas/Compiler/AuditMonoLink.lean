import lemmas.Compiler.CompSccOfSoftMem
import lemmas.Compiler.CompSccOfSweepNest
import lemmas.Compiler.CompKernSoft
import lemmas.Compiler.CompRunStCons
import lemmas.Compiler.CompMonoLinkMiss
import lemmas.Compiler.CompRunTNClass
import lemmas.Compiler.CompSccOfAny
import lemmas.Compiler.CompSccOfAnyK
import lemmas.Compiler.CompSccOfHeightEnv
import lemmas.Compiler.CompMonoLinkDec
import lemmas.Compiler.CompSccOfRank
import lemmas.Compiler.CompMonoLinkStr
import lemmas.Compiler.CompMonoLinkTop5
import lemmas.Compiler.CompMonoLinkSccs
import lemmas.Compiler.CompSccOfSoftSim
import lemmas.Compiler.CompRunSoftRes
import lemmas.Compiler.CompMonoLinkTop6
import lemmas.Compiler.CompSccOfSweepMiss
import lemmas.Compiler.CompMonoLinkRing
import lemmas.Compiler.CompRunSoftChain2
import lemmas.Compiler.CompRunSoftKept
import lemmas.Compiler.CompRingNeed
import lemmas.Ska.CompRingCheck
import lemmas.Glue.UnaryGate8

/-! The axioms of the link of `+compiled-mono` and of the run at `mono` `|` (README Gaps 19 (g)).
`CompSccOfAny`, `PokeLinkGood` and track I's `CompSccLoop*` import together since the renames of
`swG` and `sw_gate` (`csSwG`, `csSw_gate`); this file stays apart from `AuditRunDirect.lean` to keep
that one's imports light. -/

#print axioms Formalization.Compiler.monoArm_eq
#print axioms Formalization.Compiler.cuArm_at
#print axioms Formalization.Compiler.monoRaw_hit
#print axioms Formalization.Compiler.monoLinkAt_of
#print axioms Formalization.Compiler.compileUnaryP_gate
#print axioms Formalization.Compiler.mono_slam
#print axioms Formalization.Compiler.mono_tail
#print axioms Formalization.Compiler.mono_get
#print axioms Formalization.Compiler.monoRaw_miss
#print axioms Formalization.Compiler.monoMissAt_of
#print axioms Formalization.Compiler.unaryImageAt_of_gate
#print axioms Formalization.Compiler.monoLinkGood_of_image
#print axioms Formalization.Compiler.cu_gate_dir_scc
#print axioms Formalization.Compiler.comp_run_n2_directNTT
#print axioms Formalization.Compiler.res_n2_directN
#print axioms Formalization.Compiler.comp_run_dirTN
#print axioms Formalization.Compiler.comp_run_n6_allRTN
#print axioms Formalization.Compiler.callOkTN_of_read
#print axioms Formalization.Compiler.callOkTN_of_E
#print axioms Formalization.Compiler.mem_runN
#print axioms Formalization.Compiler.calleeCompiled_sccA
#print axioms Formalization.Compiler.eM_step
#print axioms Formalization.Compiler.eM_start
#print axioms Formalization.Compiler.callOkTN_of_IP
#print axioms Formalization.Compiler.needRead_member
#print axioms Formalization.Compiler.sureNoun_done
#print axioms Formalization.Compiler.callOkTN_member
#print axioms Formalization.Compiler.callOkTN_out
#print axioms Formalization.Compiler.memDoneCall_of
#print axioms Formalization.Compiler.memDoneCall_of_rest
#print axioms Formalization.Compiler.sccLoopAtA_real
#print axioms Formalization.Compiler.callAt_anyA
#print axioms Formalization.Compiler.cu_gate_dir_sccA
#print axioms Formalization.Compiler.calleeCompiled_oneKP
#print axioms Formalization.Compiler.sccCalleeA_of_real
#print axioms Formalization.Compiler.calleeCompiled_stepH
#print axioms Formalization.Compiler.calleeCompiled_heights
#print axioms Formalization.Compiler.calleeCompiled_heights0
#print axioms Formalization.Compiler.above_memS
#print axioms Formalization.Compiler.dirCallsTN_of
#print axioms Formalization.Compiler.memCallOk_of
#print axioms Formalization.Compiler.callOkTN_outW
#print axioms Formalization.Compiler.callOkTN_memOk
#print axioms Formalization.Compiler.memDoneRest_of_S
#print axioms Formalization.Compiler.sccLoopData_of_S
#print axioms Formalization.Compiler.calleeH_of_S
#print axioms Formalization.Compiler.cu_gate_dir_sccH
#print axioms Formalization.Compiler.envIt_low
#print axioms Formalization.Compiler.envLim_agree
#print axioms Formalization.Compiler.envFrom_envIt
#print axioms Formalization.Compiler.calleeCompiled_oneKA
#print axioms Formalization.Compiler.FinMap.uniBy_toNoun
#print axioms Formalization.Compiler.cacheDec_put
#print axioms Formalization.Compiler.cacheDec_uni
#print axioms Formalization.Compiler.rKD_sure
#print axioms Formalization.Compiler.calleeCompiled_sccD
#print axioms Formalization.Compiler.eMD_step
#print axioms Formalization.Compiler.eMD_start
#print axioms Formalization.Compiler.sccLoopAtD_real
#print axioms Formalization.Compiler.calleeCompiled_oneKD
#print axioms Formalization.Compiler.calleeCompiled_heightsD
#print axioms Formalization.Compiler.calleeCompiled_heights0D
#print axioms Formalization.Compiler.callOkTN_memOkD
#print axioms Formalization.Compiler.calleeH_of_SD
#print axioms Formalization.Compiler.cu_gate_dir_sccD
#print axioms Formalization.Compiler.cacheNoun_of_dec
#print axioms Formalization.Compiler.unaryImageAt_of_gateD
#print axioms Formalization.Compiler.monoLinkGood3_of_gate
#print axioms Formalization.Compiler.memCall_side
#print axioms Formalization.Compiler.memCallOk_of_rank
#print axioms Formalization.Compiler.calleeCompiled_sccDStr
#print axioms Formalization.Compiler.sccLoopAtD_realStr
#print axioms Formalization.Compiler.calleeCompiled_heights0DStr
#print axioms Formalization.Compiler.calleeH_of_SDStr
#print axioms Formalization.Compiler.nmDec_of_top
#print axioms Formalization.Compiler.cu_gate_dir_sccDStr
#print axioms Formalization.Compiler.unaryImageAt_of_gateDStr
#print axioms Formalization.Compiler.monoLinkGood3_of_gateStr
#print axioms Formalization.Compiler.memDoneCall_ofS
#print axioms Formalization.Compiler.sccLoopAtD_realS
#print axioms Formalization.Compiler.calleeCompiled_heights0DS
#print axioms Formalization.Compiler.calleeH_of_SDS
#print axioms Formalization.Compiler.memGate_cfgRealS_of
#print axioms Formalization.Compiler.cu_gate_dir_sccDS
#print axioms Formalization.Compiler.unaryImageAt_of_gateDS
#print axioms Formalization.Compiler.monoLinkGood3_of_gateS
#print axioms Formalization.Compiler.monoLinkGood5_of_gateS
#print axioms Formalization.Compiler.unaryGateAtS_of_good5
#print axioms Formalization.Compiler.pokeModel_fullReachP5S
#print axioms Formalization.Compiler.memSweepCall_of_KD
#print axioms Formalization.Compiler.memSweepCall_of_KR
#print axioms Formalization.Compiler.memGate_may_KD
#print axioms Formalization.Compiler.memGate_must_KD
#print axioms Formalization.Compiler.sccLoopDataSDStr_of_Sw
#print axioms Formalization.Compiler.sccLoopDataDS_of_Sw
#print axioms Formalization.Compiler.calleeHSDS_of_Sw
#print axioms Formalization.Compiler.sccLoopOut_of_at
#print axioms Formalization.Compiler.sccLoopGate_of_data
#print axioms Formalization.Compiler.calleeHDS_of_data
#print axioms Formalization.Compiler.calleeHSDSw_of_data
#print axioms Formalization.Compiler.topLoopS_of_Sh
#print axioms Formalization.Compiler.topDec_of_Sh
#print axioms Formalization.Compiler.gateRest5_of_Sw
#print axioms Formalization.Compiler.pokeModel_fullReachP5Sw
#print axioms Formalization.Compiler.cu_sccs_of_gateS
#print axioms Formalization.Compiler.unarySccsIs5_of_gate
#print axioms Formalization.Compiler.good5_full_stepU
#print axioms Formalization.Compiler.pokeReachGood5U
#print axioms Formalization.Compiler.pokeModel_fullReachP5U
#print axioms Formalization.SkaModel.Comp.runLCS_simD
#print axioms Formalization.Compiler.sofOff_of_dirTN
#print axioms Formalization.Compiler.memRunS_dir
#print axioms Formalization.Compiler.res_softFree
#print axioms Formalization.Compiler.softChainG_ginv
#print axioms Formalization.Compiler.pokeModel_fullReachP9U
#print axioms Formalization.Compiler.pokeModel_fullReachP6U
#print axioms Formalization.Compiler.pokeModel_fullReachP6K
#print axioms Formalization.Compiler.good6_full_stepK
#print axioms Formalization.Compiler.pokeModel_fullGood6K
#print axioms Formalization.Compiler.unarySccsIs6_of_gate
#print axioms Formalization.Compiler.unaryCacheKeeps6_of_gate
#print axioms Formalization.Compiler.cacheGood_of_gate
#print axioms Formalization.Compiler.monoLinkGood6K_of_gate
#print axioms Formalization.Compiler.gateRest5Sw_of_6
#print axioms Formalization.Compiler.mid_key
#print axioms Formalization.Compiler.sweepMiss_keeps
#print axioms Formalization.Compiler.memSweepCall_of_KDM
#print axioms Formalization.Compiler.pokeModel_fullReachP9V
#print axioms Formalization.Compiler.gateRest6All_of_7
#print axioms Formalization.Compiler.codeKeys_of_closed
#print axioms Formalization.Compiler.flagsLoob_flagsOf
#print axioms Formalization.Compiler.codeNoHot_of_noRing
#print axioms Formalization.Compiler.runLCS2_lift
#print axioms Formalization.Compiler.crxts_softFree2
#print axioms Formalization.Compiler.runLCS2_softTail_eq
#print axioms Formalization.Compiler.comp_run_n7TS2
#print axioms Formalization.Compiler.comp_run_softChain2
#print axioms Formalization.Compiler.linkM_consTail
#print axioms Formalization.Compiler.linkM_consNext
#print axioms Formalization.Compiler.linkM_consPick
#print axioms Formalization.Compiler.linkM_cons
#print axioms Formalization.Compiler.res_consM
#print axioms Formalization.Compiler.linkM_tenTail
#print axioms Formalization.Compiler.linkM_ten
#print axioms Formalization.Compiler.res_tenM
#print axioms Formalization.Compiler.callCode_softChain
-- K14: the run state as a parameter, and the hint cases on `runLCS2`
#print axioms Formalization.Compiler.lift_T
#print axioms Formalization.Compiler.linkM_congr
#print axioms Formalization.Compiler.yOkM_T
#print axioms Formalization.Compiler.YOkM.step
#print axioms Formalization.Compiler.yOkM_S
#print axioms Formalization.Compiler.crxts_n11s_drop
#print axioms Formalization.Compiler.crxts_n11s_kept
#print axioms Formalization.Compiler.crxts_n11d_drop
#print axioms Formalization.Compiler.comp_run_n11d_nd
#print axioms Formalization.Compiler.callLMR_noneH
#print axioms Formalization.Compiler.medeAllAt_empty
#print axioms Formalization.SkaModel.Comp.callLR_eq
#print axioms Formalization.SkaModel.Comp.callDMR_eq
#print axioms Formalization.SkaModel.Comp.callLMR_eq
#print axioms Formalization.SkaModel.Comp.runLCMR_eq
#print axioms Formalization.SkaModel.Comp.runLCR_eq
#print axioms Formalization.SkaModel.Comp.finishLUCMR_eq
#print axioms Formalization.SkaModel.Comp.finishLFCR_eq
#print axioms Formalization.SkaModel.Comp.ringNoun_toNoun
#print axioms Formalization.SkaModel.Comp.execPole_eraseP
#print axioms Formalization.SkaModel.Comp.execBlob_eraseB
#print axioms Formalization.SkaModel.Comp.execBlob_ringSim
#print axioms Formalization.SkaModel.Comp.execBlob_ringEq
#print axioms Formalization.SkaModel.Comp.execEntry_ringEq
#print axioms Formalization.SkaModel.Comp.goJ_caf_j
#print axioms Formalization.SkaModel.Comp.goJ_csf_j
#print axioms Formalization.SkaModel.Comp.goJ_jmf
#print axioms Formalization.SkaModel.Comp.goJ_jsf
#print axioms Formalization.SkaModel.Comp.finishLUCMR_entry
#print axioms Formalization.SkaModel.Comp.finishLFCR_entry
#print axioms Formalization.SkaModel.Comp.finishLUCMR_none
#print axioms Formalization.Compiler.cne_readR
#print axioms Formalization.Compiler.coleAt_of_empty
#print axioms Formalization.Compiler.ringOf_cole
#print axioms Formalization.Compiler.cu_gate_dirE_csiG
#print axioms Formalization.Compiler.codeRingAt_of_noRing
#print axioms Formalization.Compiler.finishLUCMR_of_noRing
#print axioms Formalization.Compiler.cu_gate_dir_sccDS
#print axioms Formalization.Compiler.gateRest5Sw_of_8
#print axioms Formalization.Compiler.unaryFinish_of_rest5
#print axioms Formalization.SkaModel.Glue.codeRingAt_of_good
#print axioms Formalization.SkaModel.Glue.unaryOut_of_gate8
#print axioms Formalization.SkaModel.Glue.unaryOutR_of_gate8
#print axioms Formalization.Compiler.crxts_n11d_kept
#print axioms Formalization.Compiler.crxts_mean_konst
#print axioms Formalization.Compiler.comp_run_mean_no
#print axioms Formalization.Compiler.partH_mean_no
#print axioms Formalization.Compiler.comp_run_n2_directNTTG
#print axioms Formalization.Compiler.comp_run_n2_callNTTG
#print axioms Formalization.Compiler.comp_run_n2_dropNTR
#print axioms Formalization.Compiler.kern_gate_all
#print axioms Formalization.Compiler.comp_kern_walk
#print axioms Formalization.Compiler.comp_kernS
#print axioms Formalization.Compiler.comp_kerfS
#print axioms Formalization.Compiler.crn_hasS
#print axioms Formalization.Compiler.comp_crash_need
#print axioms Formalization.Compiler.comp_crashNeedS
#print axioms Formalization.Compiler.comp_medeS
#print axioms Formalization.Compiler.crxts_n0
#print axioms Formalization.Compiler.crxts_n1
#print axioms Formalization.Compiler.restOK_rKD
#print axioms Formalization.Compiler.nestKind_pairs
#print axioms Formalization.Compiler.kindLeafAt_noun
#print axioms Formalization.Compiler.calleeCompiled_heightsDS
#print axioms Formalization.Compiler.cCBelowD_of_tableDS
#print axioms Formalization.Compiler.sweepMissStep_of_below
#print axioms Formalization.Compiler.memDoneCallS2_of_link
#print axioms Formalization.Compiler.memDoneCallS2_of_softChain
-- track K34: the value of `sof` at a call, soft or not
#check @Formalization.Compiler.sofRetS_test
#print axioms Formalization.Compiler.sofRetS_test
