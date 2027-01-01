import proofs.generated.Link.SoftEmit.SecondFact.s6_sure_at
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_cut_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_cut
import proofs.generated.Link.SoftEmit.SecondFact.s6_gep
import proofs.generated.Link.SoftEmit.SecondFact.s6_need_to_ordered
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_need_has_none
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_flatten_need
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_emir
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_emit
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_need_ord_alloc_regs
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_mono_try_call_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_mono_try_call
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_try
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_cons_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_cons
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_walk_emit
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_walks_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_walks
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_axes_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_axes
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_fits_0_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_fits_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_fits
import proofs.generated.Link.SoftEmit.SecondFact.s7_jmp_regs
import proofs.generated.Link.SoftEmit.SecondFact.s7_get_regs
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_free_0_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_free_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_free
import proofs.generated.Link.SoftEmit.SecondFact.s6_rets_size
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_rets_regs_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_rets_regs
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_rtls_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_rtls
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_conv
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_back
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_4_0
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_4_1
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_4
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_6
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_7
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit_8
import proofs.generated.Link.SoftEmit.SecondFact.s6_comp_soft_emit

/-
The second facts of the table `SoftEmit`: this file imports the file of every arm (`SecondFact/SLUG.lean`, one arm each; what they
share is in `SecondFact/Common.lean`), so a hand-written file imports this one.
Written by the link script proofs/generated/tools/linkgen/secondfact.py; do not edit.
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$/^8/$ s6/comp/$/soft-emit/$.
-/
