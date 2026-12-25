import proofs.generated.Link.SoftDone.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/comp/$/soft-done/^0/$ s6/comp/$/soft-done (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftDone

open Nock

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

theorem row37_checked : rowOK (store.vars base) table fuel base row37 = true := by kernel_rfl
theorem row37_claim_checked : rowCl (store.vars base) table fuel base row37 = true := by simp only [rowCl, row37_checked, Bool.or_true]
theorem row37_sock_normal : rowU base row37 = true := by kernel_rfl

theorem row38_claim_checked : rowCl (store.vars base) table fuel base row38 = true := by kernel_rfl
theorem row38_sock_normal : rowU base row38 = true := by kernel_rfl

theorem row39_claim_checked : rowCl (store.vars base) table fuel base row39 = true := by kernel_rfl
theorem row39_sock_normal : rowU base row39 = true := by kernel_rfl

theorem row40_claim_checked : rowCl (store.vars base) table fuel base row40 = true := by kernel_rfl
theorem row40_sock_normal : rowU base row40 = true := by kernel_rfl

theorem row41_checked : rowOK (store.vars base) table fuel base row41 = true := by kernel_rfl
theorem row41_claim_checked : rowCl (store.vars base) table fuel base row41 = true := by simp only [rowCl, row41_checked, Bool.or_true]
theorem row41_sock_normal : rowU base row41 = true := by kernel_rfl

theorem row42_claim_checked : rowCl (store.vars base) table fuel base row42 = true := by kernel_rfl
theorem row42_sock_normal : rowU base row42 = true := by kernel_rfl

theorem row43_checked : rowOK (store.vars base) table fuel base row43 = true := by kernel_rfl
theorem row43_claim_checked : rowCl (store.vars base) table fuel base row43 = true := by simp only [rowCl, row43_checked, Bool.or_true]
theorem row43_sock_normal : rowU base row43 = true := by kernel_rfl


end Gen.SoftDone
end Link
end Formalization
