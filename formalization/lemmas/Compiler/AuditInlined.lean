import lemmas.Compiler.CompInlinedL4
import lemmas.Compiler.CompInlinedL5
import lemmas.Compiler.CompInlinedL6
import lemmas.Compiler.CompTarjanBridge
import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.InlGateState
import lemmas.Compiler.CompSofValue
import lemmas.Compiler.CompSccOfSoftOneRunSoft
import lemmas.Compiler.CompSccOfSoftCall

/-! `#print axioms` of the pill link of `+inlined` (track Q, Gaps 28). -/

open Formalization Formalization.Compiler

#print axioms nsz_go
#print axioms nsz_gate
#print axioms inl_trap
#print axioms sing_test
#print axioms inl_b2
#print axioms inlWalk_mono
#print axioms inlinedM_mono
#print axioms inlinedM_det
#print axioms inl_gate_fuel
#print axioms hotN_of
#print axioms inlCoh_empty
#print axioms inl_pill_gate
#print axioms inl_pill_keep
#print axioms sccQ_closed
#print axioms sccsHas_calls
#print axioms inl_pill_closed
#print axioms inlKeep_closed
#print axioms oneRunS_of_run
#print axioms inlWalk_some
#print axioms inlinedM_rank
#print axioms inlRank_ok
#print axioms inlinedM_returns
#print axioms inlinedM_returns_ex
#print axioms inlWalk_congr
#print axioms inlinedM_congr
#print axioms inlinedM_addsTo
#print axioms inlCohM_addsTo
#print axioms callsOf_addsTo
#print axioms singleScc_addsTo
#print axioms inlCoh_of_M
#print axioms inlCohM_jets
#print axioms hrun_hint
#print axioms oneRunS_of_hint
#print axioms runLCS2_simH
#print axioms hintSoundM_of_ana
#print axioms hintCallsM_of_E
#print axioms callOkTG_of_ana
#print axioms noMean_of_okC
#print axioms oneRunS_of_step
#print axioms oneRunS_of_noCall
#print axioms partH_n2_key
#print axioms partH_mean
#print axioms res_n2_directNR
#print axioms comp_run_hintM
#print axioms callsN_of
#print axioms sccsSingle_of_is
#print axioms inlGateSt_good
#print axioms inlGateSt_reached
#print axioms inlGateSt_i17
#print axioms hcoh_of_entries
#print axioms sof_value
#print axioms sof_test
#print axioms sof_off
#print axioms sofRetN_of_test
#print axioms sof_off_ana
#print axioms sofRetN_of_ana
#print axioms inlCoh_of_entries
#print axioms inlOK_ent
#print axioms inlOf_M
#print axioms inlOf_C
#print axioms oneRunS_of_link
#print axioms oneRunS_of_softChain
#print axioms sofRetS_of_test
#print axioms softCallOk_of_state
#print axioms softCallOk_of_read
#print axioms comp_run_softChain2
#print axioms softCallOk_mem
#print axioms callNounMT_of_g
#print axioms callOkTNG_of_IP
#print axioms codeOf_of_pure
#print axioms hasInF_setOne_ne
#print axioms callOkTNG_one
#print axioms oneRunS_of_calls
#print axioms oneCalleeS_of_calls
#print axioms sccSet_addsTo
#print axioms inlSt_addsTo
#print axioms inlEnt_of_rest
#print axioms inl_full_stepK
#print axioms ccc_scc_eq
#print axioms cccMiss_soft
#print axioms oneRunS_of_link
#print axioms oneRunS_of_run
#print axioms SkaModel.Comp.softShape_n2
#print axioms SkaModel.Comp.sfClosed_softShape
#print axioms oneCall_facts
#print axioms softChain_call
#print axioms softChain_n1
#print axioms softChainOk2_of_shape
#print axioms softChain_form
#print axioms softChain_bells
#print axioms softChain_sound
#print axioms softChain_static
#print axioms SkaModel.Comp.softShape_sf
#print axioms softCallOk_one
#print axioms oneRunS_of_soft
