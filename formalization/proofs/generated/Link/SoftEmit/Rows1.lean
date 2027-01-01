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

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := by kernel_rfl
theorem row11_claim_checked : rowCl (store.vars base) table fuel base row11 = true := by simp only [rowCl, row11_checked, Bool.or_true]
theorem row11_sock_normal : rowU base row11 = true := by kernel_rfl

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := by kernel_rfl
theorem row12_claim_checked : rowCl (store.vars base) table fuel base row12 = true := by simp only [rowCl, row12_checked, Bool.or_true]
theorem row12_sock_normal : rowU base row12 = true := by kernel_rfl

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl
theorem row13_claim_checked : rowCl (store.vars base) table fuel base row13 = true := by simp only [rowCl, row13_checked, Bool.or_true]
theorem row13_sock_normal : rowU base row13 = true := by kernel_rfl

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := by kernel_rfl
theorem row14_claim_checked : rowCl (store.vars base) table fuel base row14 = true := by simp only [rowCl, row14_checked, Bool.or_true]
theorem row14_sock_normal : rowU base row14 = true := by kernel_rfl

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := by kernel_rfl
theorem row15_claim_checked : rowCl (store.vars base) table fuel base row15 = true := by simp only [rowCl, row15_checked, Bool.or_true]
theorem row15_sock_normal : rowU base row15 = true := by kernel_rfl

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := by kernel_rfl
theorem row16_claim_checked : rowCl (store.vars base) table fuel base row16 = true := by simp only [rowCl, row16_checked, Bool.or_true]
theorem row16_sock_normal : rowU base row16 = true := by kernel_rfl

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := by kernel_rfl
theorem row17_claim_checked : rowCl (store.vars base) table fuel base row17 = true := by simp only [rowCl, row17_checked, Bool.or_true]
theorem row17_sock_normal : rowU base row17 = true := by kernel_rfl

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := by kernel_rfl
theorem row18_claim_checked : rowCl (store.vars base) table fuel base row18 = true := by simp only [rowCl, row18_checked, Bool.or_true]
theorem row18_sock_normal : rowU base row18 = true := by kernel_rfl

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := by kernel_rfl
theorem row19_claim_checked : rowCl (store.vars base) table fuel base row19 = true := by simp only [rowCl, row19_checked, Bool.or_true]
theorem row19_sock_normal : rowU base row19 = true := by kernel_rfl

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := by kernel_rfl
theorem row20_claim_checked : rowCl (store.vars base) table fuel base row20 = true := by simp only [rowCl, row20_checked, Bool.or_true]
theorem row20_sock_normal : rowU base row20 = true := by kernel_rfl

theorem row21_checked : rowOK (store.vars base) table fuel base row21 = true := by kernel_rfl
theorem row21_claim_checked : rowCl (store.vars base) table fuel base row21 = true := by simp only [rowCl, row21_checked, Bool.or_true]
theorem row21_sock_normal : rowU base row21 = true := by kernel_rfl


end Gen.SoftEmit
end Link
end Formalization
