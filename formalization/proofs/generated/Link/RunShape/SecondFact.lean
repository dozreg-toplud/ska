import proofs.generated.Link.RunShape.SecondFact.s7_need_ordered
import proofs.generated.Link.RunShape.SecondFact.s15_set_0_4
import proofs.generated.Link.RunShape.SecondFact.s6_sure_ordered
import proofs.generated.Link.RunShape.SecondFact.s6_laze_way
import proofs.generated.Link.RunShape.SecondFact.s6_laze_ent
import proofs.generated.Link.RunShape.SecondFact.s6_look_ord_0_0
import proofs.generated.Link.RunShape.SecondFact.s6_look_ord_0
import proofs.generated.Link.RunShape.SecondFact.s6_looks
import proofs.generated.Link.RunShape.SecondFact.s6_look_ord
import proofs.generated.Link.RunShape.SecondFact.s6_uni_need_ord
import proofs.generated.Link.RunShape.SecondFact.s6_laze_want_0
import proofs.generated.Link.RunShape.SecondFact.s6_laze_want
import proofs.generated.Link.RunShape.SecondFact.s6_lax_ord
import proofs.generated.Link.RunShape.SecondFact.s6_lay_join
import proofs.generated.Link.RunShape.SecondFact.s6_lay_slot
import proofs.generated.Link.RunShape.SecondFact.s6_lay_edit
import proofs.generated.Link.RunShape.SecondFact.s6_comp_callee_rets
import proofs.generated.Link.RunShape.SecondFact.s6_comp_lay_of_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_lay_of
import proofs.generated.Link.RunShape.SecondFact.s6_movable
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_soft_ok_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_soft_ok
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_lerf
import proofs.generated.Link.RunShape.SecondFact.s8_safe_nomm
import proofs.generated.Link.RunShape.SecondFact.s8_safe_fol_fol
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_none_equivalent
import proofs.generated.Link.RunShape.SecondFact.s6_comp_split_sure_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_split_sure
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_ent_if
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_split_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_split
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_ent_ne
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_copy_1
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_copy_3
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_copy
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_from_sure_2
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_from_sure
import proofs.generated.Link.RunShape.SecondFact.s6_comp_ent_ne
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_from_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_from
import proofs.generated.Link.RunShape.SecondFact.s6_gep
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_into_sure_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_into_sure_1_0
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_into_sure_1
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_into_sure
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_into_0_for_sure
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_into_for_sure
import proofs.generated.Link.RunShape.SecondFact.s6_hinted
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_past
import proofs.generated.Link.RunShape.SecondFact.s6_need_soft
import proofs.generated.Link.RunShape.SecondFact.s6_need_ord_edit
import proofs.generated.Link.RunShape.SecondFact.s6_sound_far
import proofs.generated.Link.RunShape.SecondFact.s6_comp_sound_with_code
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_past_if
import proofs.generated.Link.RunShape.SecondFact.s6_comp_ent_if
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_bound
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_side
import proofs.generated.Link.RunShape.SecondFact.s6_comp_laze_sect
import proofs.generated.Link.RunShape.SecondFact.s8_eval_finalized_0_have_0
import proofs.generated.Link.RunShape.SecondFact.s8_eval_finalized_0_have
import proofs.generated.Link.RunShape.SecondFact.s8_eval_finalized_0
import proofs.generated.Link.RunShape.SecondFact.s8_eval_finalized
import proofs.generated.Link.RunShape.SecondFact.s6_comp_mean_konst_with_code
import proofs.generated.Link.RunShape.SecondFact.s6_comp_callee_sure
import proofs.generated.Link.RunShape.SecondFact.s6_comp_cell_sound
import proofs.generated.Link.RunShape.SecondFact.s6_comp_rets_ord

/-
The second facts of the table `RunShape`: this file imports the file of every arm (`SecondFact/SLUG.lean`, one arm each; what they
share is in `SecondFact/Common.lean`), so a hand-written file imports this one.
Written by the link script proofs/generated/tools/linkgen/secondfact.py; do not edit.
Arms: s7/need-ordered/$ s15/set/$/^0/$#4 s6/sure-ordered/$ s6/laze-way/$ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/uni-need-ord/$ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/laze-none-equivalent/$ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/laze-ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/laze-ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-from/$/^0/$ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$@for-sure s6/comp/$/laze-into/$@for-sure s6/hinted/$ s6/comp/$/laze-past/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$ s6/comp/$/sound/$@with-code s6/comp/$/laze-past-if/$ s6/comp/$/ent-if/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$@with-code s6/comp/$/callee-sure/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$.
-/
