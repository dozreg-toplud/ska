import proofs.generated.Link.Alias.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s7/jmp/$+ s7/pole/$+ s5/alias/$/^0/rn/$ s5/alias/$/^0/join-reg/$ s5/alias/$/^0/param-info/$/^0/$ s5/alias/$/^0/param-info/$ s5/alias/$/^0/join-info/$/^0/$ s5/alias/$/^0/join-info/$ s5/alias/$/^0/join-imms/$/^0/$ s5/alias/$/^0/join-imms/$ s5/alias/$/^0/$/^0/$ s5/alias/$/^0/$/^1/$ s5/alias/$/^0/$/^2/$ s5/alias/$/^0/$/^9/$ s5/alias/$/^0/$/^10/$ s5/alias/$/^0/$/^11/$/^0/$ s5/alias/$/^0/$/^11/$ s5/alias/$/^0/$/^12/$/^3/$ s5/alias/$/^0/$/^12/$/^4/$ s5/alias/$/^0/$/^12/$ s5/alias/$/^0/$+ s5/alias/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Alias

open Nock

theorem row27_checked : rowOK (store.vars base) table fuel base row27 = true := by kernel_rfl
theorem row27_claim_checked : rowCl (store.vars base) table fuel base row27 = true := by simp only [rowCl, row27_checked, Bool.or_true]
theorem row27_sock_normal : rowU base row27 = true := by kernel_rfl

theorem row28_claim_checked : rowCl (store.vars base) table fuel base row28 = true := by kernel_rfl
theorem row28_sock_normal : rowU base row28 = true := by kernel_rfl

theorem row29_claim_checked : rowCl (store.vars base) table fuel base row29 = true := by kernel_rfl
theorem row29_sock_normal : rowU base row29 = true := by kernel_rfl

theorem row30_claim_checked : rowCl (store.vars base) table fuel base row30 = true := by kernel_rfl
theorem row30_sock_normal : rowU base row30 = true := by kernel_rfl

theorem row31_checked : rowOK (store.vars base) table fuel base row31 = true := by kernel_rfl
theorem row31_claim_checked : rowCl (store.vars base) table fuel base row31 = true := by simp only [rowCl, row31_checked, Bool.or_true]
theorem row31_sock_normal : rowU base row31 = true := by kernel_rfl

theorem row32_checked : rowOK (store.vars base) table fuel base row32 = true := by kernel_rfl
theorem row32_claim_checked : rowCl (store.vars base) table fuel base row32 = true := by simp only [rowCl, row32_checked, Bool.or_true]
theorem row32_sock_normal : rowU base row32 = true := by kernel_rfl

theorem row33_claim_checked : rowCl (store.vars base) table fuel base row33 = true := by kernel_rfl
theorem row33_sock_normal : rowU base row33 = true := by kernel_rfl

theorem row34_claim_checked : rowCl (store.vars base) table fuel base row34 = true := by kernel_rfl
theorem row34_sock_normal : rowU base row34 = true := by kernel_rfl

theorem row35_claim_checked : rowCl (store.vars base) table fuel base row35 = true := by kernel_rfl
theorem row35_sock_normal : rowU base row35 = true := by kernel_rfl


end Gen.Alias
end Link
end Formalization
