import proofs.generated.Link.SoftEmit.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$/^8/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

open Nock

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := by kernel_rfl
theorem row22_claim_checked : rowCl (store.vars base) table fuel base row22 = true := by simp only [rowCl, row22_checked, Bool.or_true]
theorem row22_sock_normal : rowU base row22 = true := by kernel_rfl

theorem row23_checked : rowOK (store.vars base) table fuel base row23 = true := by kernel_rfl
theorem row23_claim_checked : rowCl (store.vars base) table fuel base row23 = true := by simp only [rowCl, row23_checked, Bool.or_true]
theorem row23_sock_normal : rowU base row23 = true := by kernel_rfl

theorem row24_checked : rowOK (store.vars base) table fuel base row24 = true := by kernel_rfl
theorem row24_claim_checked : rowCl (store.vars base) table fuel base row24 = true := by simp only [rowCl, row24_checked, Bool.or_true]
theorem row24_sock_normal : rowU base row24 = true := by kernel_rfl

theorem row25_checked : rowOK (store.vars base) table fuel base row25 = true := by kernel_rfl
theorem row25_claim_checked : rowCl (store.vars base) table fuel base row25 = true := by simp only [rowCl, row25_checked, Bool.or_true]
theorem row25_sock_normal : rowU base row25 = true := by kernel_rfl

theorem row26_checked : rowOK (store.vars base) table fuel base row26 = true := by kernel_rfl
theorem row26_claim_checked : rowCl (store.vars base) table fuel base row26 = true := by simp only [rowCl, row26_checked, Bool.or_true]
theorem row26_sock_normal : rowU base row26 = true := by kernel_rfl

theorem row27_checked : rowOK (store.vars base) table fuel base row27 = true := by kernel_rfl
theorem row27_claim_checked : rowCl (store.vars base) table fuel base row27 = true := by simp only [rowCl, row27_checked, Bool.or_true]
theorem row27_sock_normal : rowU base row27 = true := by kernel_rfl

theorem row28_checked : rowOK (store.vars base) table fuel base row28 = true := by kernel_rfl
theorem row28_claim_checked : rowCl (store.vars base) table fuel base row28 = true := by simp only [rowCl, row28_checked, Bool.or_true]
theorem row28_sock_normal : rowU base row28 = true := by kernel_rfl

theorem row29_checked : rowOK (store.vars base) table fuel base row29 = true := by kernel_rfl
theorem row29_claim_checked : rowCl (store.vars base) table fuel base row29 = true := by simp only [rowCl, row29_checked, Bool.or_true]
theorem row29_sock_normal : rowU base row29 = true := by kernel_rfl

theorem row30_checked : rowOK (store.vars base) table fuel base row30 = true := by kernel_rfl
theorem row30_claim_checked : rowCl (store.vars base) table fuel base row30 = true := by simp only [rowCl, row30_checked, Bool.or_true]
theorem row30_sock_normal : rowU base row30 = true := by kernel_rfl

theorem row31_checked : rowOK (store.vars base) table fuel base row31 = true := by kernel_rfl
theorem row31_claim_checked : rowCl (store.vars base) table fuel base row31 = true := by simp only [rowCl, row31_checked, Bool.or_true]
theorem row31_sock_normal : rowU base row31 = true := by kernel_rfl

theorem row32_checked : rowOK (store.vars base) table fuel base row32 = true := by kernel_rfl
theorem row32_claim_checked : rowCl (store.vars base) table fuel base row32 = true := by simp only [rowCl, row32_checked, Bool.or_true]
theorem row32_sock_normal : rowU base row32 = true := by kernel_rfl


end Gen.SoftEmit
end Link
end Formalization
