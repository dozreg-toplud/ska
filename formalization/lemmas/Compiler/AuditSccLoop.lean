import lemmas.Ska.SccLoopData
import lemmas.Ska.SccLoopSoftFinCheck
import lemmas.Ska.SccLoopSoftShapeCheck
import lemmas.Compiler.CompSccLoopSoft2Loop
import lemmas.Compiler.CompSccLoopSoftTryAnd
import lemmas.Compiler.CompSccLoopSoftTryFlag
import lemmas.Compiler.CompSccLoopSoftCutAll

/-! The axioms of the theorems of `Ska/SccLoop.lean`, `Ska/SccLoopMsg.lean` and `Ska/SccLoopCycle.lean`
(README Gaps 21): each must print
`[propext, Classical.choice, Quot.sound]` or a subset. -/

open Formalization.SkaModel.SccLoop

#print axioms foldl_noany
#print axioms loop_total
#print axioms compileSccIn_total
#print axioms quiet_clean
#print axioms sweepStep_psi
#print axioms Formalization.Compiler.csiFix_cut
#print axioms Formalization.Compiler.csf_fix
#print axioms Formalization.Compiler.csf_trap
#print axioms Formalization.Compiler.csf_trap_end
#print axioms Formalization.Compiler.csf_trap_rec
#print axioms Formalization.Compiler.tickMap_get
#print axioms Formalization.Compiler.tickMap_put
#print axioms Formalization.Compiler.stN_st0
#print axioms Formalization.Compiler.sw_dirty
#print axioms Formalization.Compiler.sw_keep
#print axioms Formalization.Compiler.sw_mem
#print axioms Formalization.Compiler.sw_st
#print axioms Formalization.Compiler.csSw_gate
#print axioms Formalization.Compiler.sw_fold
#print axioms Formalization.Compiler.sw_roll
#print axioms Formalization.Compiler.fin_fold
#print axioms Formalization.Compiler.fin_scc_gate
#print axioms Formalization.Compiler.may_map_bunt
#print axioms Formalization.Compiler.may_roll
#print axioms Formalization.Compiler.top_gate
#print axioms Formalization.Compiler.csf_rec
#print axioms Formalization.Compiler.csf_fin
#print axioms Formalization.Compiler.final_congr
#print axioms Formalization.Compiler.trap_loop
#print axioms Formalization.Compiler.csf_fix_loop
#print axioms Formalization.Compiler.csi_to_fix
#print axioms Formalization.Compiler.csi_gate_loop
#print axioms Formalization.SkaModel.SccLoop.dfsF_total
#print axioms Formalization.SkaModel.SccLoop.dfsOrder_sub
#print axioms Formalization.Compiler.ord_trap
#print axioms Formalization.Compiler.csf_order
#print axioms Formalization.Compiler.rep_gate_kinv
#print axioms Formalization.Compiler.csi_kids
#print axioms Formalization.Compiler.csi_done_false
#print axioms Formalization.Compiler.kids_self
#print axioms Formalization.SkaModel.SccLoop.compileSccIn_ml_some
#print axioms Formalization.SkaModel.SccLoop.compileSccIn_ml_out
#print axioms Formalization.Compiler.csi_levy_miss
#print axioms Formalization.Compiler.top_of_exact
#print axioms Formalization.Compiler.kids_facts
#print axioms Formalization.Compiler.csi_gate_loop_d
#print axioms Formalization.Compiler.csi_gate_ranked
#print axioms Formalization.Compiler.ccc_csi_open
#print axioms Formalization.Compiler.cccMiss_of_loop

-- Gaps 21.14 (the print, the member gate on `%done` for a real SCC)
#print axioms Formalization.Compiler.printId_pill
#print axioms Formalization.Compiler.mem_to_finish_R
#print axioms Formalization.Compiler.mem_prod_newM
#print axioms Formalization.Compiler.mem_prod_oldM
#print axioms Formalization.Compiler.mem_gate_done_R
#print axioms Formalization.SkaModel.SccLoop.compReal_done
#print axioms Formalization.SkaModel.SccLoop.toStraightF_need
#print axioms Formalization.SkaModel.SccLoop.finishLFC_need
#print axioms Formalization.Compiler.memMovedN_was
#print axioms Formalization.Compiler.memChgN_loob
#print axioms Formalization.Compiler.memChgO_loob
#print axioms Formalization.Compiler.csMlExact_put
#print axioms Formalization.Compiler.csSureHolds_put
#print axioms Formalization.Compiler.csAgreeIP_put
#print axioms Formalization.Compiler.csExt_put
#print axioms Formalization.Compiler.csQK_put
#print axioms Formalization.Compiler.rK_sure
#print axioms Formalization.Compiler.memDoneM_eq
#print axioms Formalization.Compiler.mem_done_step
#print axioms Formalization.Compiler.memGate_done_real
#print axioms Formalization.Compiler.sure_miss_of_agree
#print axioms Formalization.SkaModel.Comp.simS_bind
#print axioms Formalization.SkaModel.SccLoop.compRealS_done
#print axioms Formalization.Compiler.sdArm_eq
#print axioms Formalization.Compiler.mlStr_put
#print axioms Formalization.Compiler.loopRS_reset
#print axioms Formalization.Compiler.loopRS_put
#print axioms Formalization.Compiler.ml_decode
#print axioms Formalization.Compiler.mem_done_stepStr
#print axioms Formalization.Compiler.memGate_done_realStr
#print axioms Formalization.Compiler.memGate_done_KStr
#print axioms Formalization.Compiler.csi_gate_loop_dStr
#print axioms Formalization.Compiler.csi_gate_rankedStr
#print axioms Formalization.Compiler.csi_gate_ranked_dec
#print axioms Formalization.Compiler.se_at
#print axioms Formalization.Compiler.se_slam
#print axioms Formalization.Compiler.se_nil
#print axioms Formalization.Compiler.se_end
#print axioms Formalization.Compiler.csiDec_of_loop
#print axioms Formalization.Compiler.axsRel_put
#print axioms Formalization.Compiler.sa_trap
#print axioms Formalization.Compiler.se_axs
#print axioms Formalization.Compiler.sx_this
#print axioms Formalization.Compiler.sk_gate
#print axioms Formalization.Compiler.sk_trap
#print axioms Formalization.Compiler.se_cut
#print axioms Formalization.Compiler.se_ops
#print axioms Formalization.Compiler.se_tries
#print axioms Formalization.Compiler.se_hed
#print axioms Formalization.Compiler.se_bad
#print axioms Formalization.Compiler.softCuts_tops
#print axioms Formalization.Compiler.se_pre
#print axioms Formalization.Compiler.se_emit
#print axioms Formalization.Compiler.sask_gate
#print axioms Formalization.Compiler.czS_loop
#print axioms Formalization.Compiler.czS_all
#print axioms Formalization.Compiler.comp_coerce_lazy_allS
#print axioms Formalization.Compiler.sd_trapP
#print axioms Formalization.Compiler.sd_treeS
#print axioms Formalization.Compiler.finishLFCS_tail
#print axioms Formalization.Compiler.fin_gate_ts_BS
#print axioms Formalization.Compiler.fin_gate_finishLFCS_B
#print axioms Formalization.Compiler.fin_gate_finishLFCS_BC
#print axioms Formalization.Compiler.memDoneMS_eqP
#print axioms Formalization.Compiler.finishLFCS_need
#print axioms Formalization.Compiler.mem_gate_done_RS
#print axioms Formalization.Compiler.mem_done_stepS
#print axioms Formalization.Compiler.memGate_done_realS
#print axioms Formalization.Compiler.memGate_done_KS

-- the `%must` / `%may` steps (Gaps 21.18), merged from `AuditSccLoopShape.lean` now that the `liftS` clash is gone
#print axioms Formalization.SkaModel.SccLoop.compReal_sweep
#print axioms Formalization.Compiler.mem_entryX
#print axioms Formalization.Compiler.mem_afterX
#print axioms Formalization.Compiler.fin_placeholder
#print axioms Formalization.Compiler.mem_prod_newX
#print axioms Formalization.Compiler.mem_prod_oldX
#print axioms Formalization.Compiler.mem_gate_sweep_R
#print axioms Formalization.Compiler.memChgTN_loob
#print axioms Formalization.Compiler.topH_nil
#print axioms Formalization.Compiler.topH_of_topN
#print axioms Formalization.Compiler.mem_sweep_step
#print axioms Formalization.Compiler.memGate_sweep_real
#print axioms Formalization.Compiler.memGate_may_K
#print axioms Formalization.Compiler.memGate_must_K
-- one model with soft members, the loop with soft members, `hreq` (Gaps 21.19)
#print axioms Formalization.SkaModel.SccLoop.member_cfg_congr
#print axioms Formalization.SkaModel.SccLoop.cfgRealSS_member_sweep
#print axioms Formalization.Compiler.memGate_congr
#print axioms Formalization.Compiler.csi_gate_ranked_soft
#print axioms Formalization.SkaModel.SccLoop.cfgRealSS2_eq
#print axioms Formalization.Compiler.memShapeBranch_iffA
#print axioms Formalization.Compiler.needRead_memberT
#print axioms Formalization.Compiler.shapeOK_of_Q
#print axioms Formalization.Compiler.shapeCall_of_left
#print axioms Formalization.Compiler.memSweepCall_of_A
#print axioms Formalization.Compiler.csi_gate_ranked_soft2
#print axioms Formalization.Compiler.cfgRealSS2_member_sweep
#print axioms Formalization.Compiler.compRealS2_done
#print axioms Formalization.Compiler.finishLFCS2_need
#print axioms Formalization.Compiler.mem_done_stepS2
#print axioms Formalization.Compiler.memGate_done_realS2
#print axioms Formalization.Compiler.memGate_done_KS2
#print axioms Formalization.Compiler.csi_gate_ranked_soft2F
#print axioms Formalization.Compiler.tl_lat
#print axioms Formalization.Compiler.tl_tom
#print axioms Formalization.Compiler.tc_gate
#print axioms Formalization.Compiler.tc_push
#print axioms Formalization.Compiler.tz_ec_gate
#print axioms Formalization.Compiler.tz_pes
#print axioms Formalization.Compiler.tz_fail
#print axioms Formalization.Compiler.tf_def
#print axioms Formalization.Compiler.tf_trap
#print axioms Formalization.Compiler.tf_test
#print axioms Formalization.Compiler.tw_loop
#print axioms Formalization.Compiler.tw_last
#print axioms Formalization.Compiler.ta_and
#print axioms Formalization.Compiler.ta_tail_eq
#print axioms Formalization.Compiler.ty_try
#print axioms Formalization.Compiler.sq_sa_gate
#print axioms Formalization.Compiler.sq_sp_gate
#print axioms Formalization.Compiler.sq_sx
