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

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := by kernel_rfl
theorem row22_claim_checked : rowCl (store.vars base) table fuel base row22 = true := by simp only [rowCl, row22_checked, Bool.or_true]
theorem row22_sock_normal : rowU base row22 = true := by kernel_rfl

theorem row23_claim_checked : rowCl (store.vars base) table fuel base row23 = true := by kernel_rfl
theorem row23_sock_normal : rowU base row23 = true := by kernel_rfl

theorem row24_claim_checked : rowCl (store.vars base) table fuel base row24 = true := by kernel_rfl
theorem row24_sock_normal : rowU base row24 = true := by kernel_rfl

theorem row25_claim_checked : rowCl (store.vars base) table fuel base row25 = true := by kernel_rfl
theorem row25_sock_normal : rowU base row25 = true := by kernel_rfl

theorem row26_claim_checked : rowCl (store.vars base) table fuel base row26 = true := by kernel_rfl
theorem row26_sock_normal : rowU base row26 = true := by kernel_rfl


end Gen.Alias
end Link
end Formalization
