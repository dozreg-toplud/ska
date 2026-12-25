import proofs.generated.Link.SoftEmit.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

open Nock

theorem row30_checked : rowOK (store.vars base) table fuel base row30 = true := by kernel_rfl
theorem row30_claim_checked : rowCl (store.vars base) table fuel base row30 = true := by simp only [rowCl, row30_checked, Bool.or_true]
theorem row30_sock_normal : rowU base row30 = true := by kernel_rfl

theorem row31_checked : rowOK (store.vars base) table fuel base row31 = true := by kernel_rfl
theorem row31_claim_checked : rowCl (store.vars base) table fuel base row31 = true := by simp only [rowCl, row31_checked, Bool.or_true]
theorem row31_sock_normal : rowU base row31 = true := by kernel_rfl

theorem row32_checked : rowOK (store.vars base) table fuel base row32 = true := by kernel_rfl
theorem row32_claim_checked : rowCl (store.vars base) table fuel base row32 = true := by simp only [rowCl, row32_checked, Bool.or_true]
theorem row32_sock_normal : rowU base row32 = true := by kernel_rfl

theorem row33_checked : rowOK (store.vars base) table fuel base row33 = true := by kernel_rfl
theorem row33_claim_checked : rowCl (store.vars base) table fuel base row33 = true := by simp only [rowCl, row33_checked, Bool.or_true]
theorem row33_sock_normal : rowU base row33 = true := by kernel_rfl

theorem row34_checked : rowOK (store.vars base) table fuel base row34 = true := by kernel_rfl
theorem row34_claim_checked : rowCl (store.vars base) table fuel base row34 = true := by simp only [rowCl, row34_checked, Bool.or_true]
theorem row34_sock_normal : rowU base row34 = true := by kernel_rfl

theorem row35_checked : rowOK (store.vars base) table fuel base row35 = true := by kernel_rfl
theorem row35_claim_checked : rowCl (store.vars base) table fuel base row35 = true := by simp only [rowCl, row35_checked, Bool.or_true]
theorem row35_sock_normal : rowU base row35 = true := by kernel_rfl

theorem row36_claim_checked : rowCl (store.vars base) table fuel base row36 = true := by kernel_rfl
theorem row36_sock_normal : rowU base row36 = true := by kernel_rfl

theorem row37_claim_checked : rowCl (store.vars base) table fuel base row37 = true := by kernel_rfl
theorem row37_sock_normal : rowU base row37 = true := by kernel_rfl

theorem row38_claim_checked : rowCl (store.vars base) table fuel base row38 = true := by kernel_rfl
theorem row38_sock_normal : rowU base row38 = true := by kernel_rfl

theorem row39_claim_checked : rowCl (store.vars base) table fuel base row39 = true := by kernel_rfl
theorem row39_sock_normal : rowU base row39 = true := by kernel_rfl


end Gen.SoftEmit
end Link
end Formalization
