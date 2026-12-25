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

theorem row44_claim_checked : rowCl (store.vars base) table fuel base row44 = true := by kernel_rfl
theorem row44_sock_normal : rowU base row44 = true := by kernel_rfl

theorem row45_checked : rowOK (store.vars base) table fuel base row45 = true := by kernel_rfl
theorem row45_claim_checked : rowCl (store.vars base) table fuel base row45 = true := by simp only [rowCl, row45_checked, Bool.or_true]
theorem row45_sock_normal : rowU base row45 = true := by kernel_rfl

theorem row46_checked : rowOK (store.vars base) table fuel base row46 = true := by kernel_rfl
theorem row46_claim_checked : rowCl (store.vars base) table fuel base row46 = true := by simp only [rowCl, row46_checked, Bool.or_true]
theorem row46_sock_normal : rowU base row46 = true := by kernel_rfl

theorem row47_claim_checked : rowCl (store.vars base) table fuel base row47 = true := by kernel_rfl
theorem row47_sock_normal : rowU base row47 = true := by kernel_rfl

theorem row48_claim_checked : rowCl (store.vars base) table fuel base row48 = true := by kernel_rfl
theorem row48_sock_normal : rowU base row48 = true := by kernel_rfl

theorem row49_claim_checked : rowCl (store.vars base) table fuel base row49 = true := by kernel_rfl
theorem row49_sock_normal : rowU base row49 = true := by kernel_rfl

theorem row50_checked : rowOK (store.vars base) table fuel base row50 = true := by kernel_rfl
theorem row50_claim_checked : rowCl (store.vars base) table fuel base row50 = true := by simp only [rowCl, row50_checked, Bool.or_true]
theorem row50_sock_normal : rowU base row50 = true := by kernel_rfl

theorem row51_checked : rowOK (store.vars base) table fuel base row51 = true := by kernel_rfl
theorem row51_claim_checked : rowCl (store.vars base) table fuel base row51 = true := by simp only [rowCl, row51_checked, Bool.or_true]
theorem row51_sock_normal : rowU base row51 = true := by kernel_rfl

theorem row52_claim_checked : rowCl (store.vars base) table fuel base row52 = true := by kernel_rfl
theorem row52_sock_normal : rowU base row52 = true := by kernel_rfl

theorem row53_claim_checked : rowCl (store.vars base) table fuel base row53 = true := by kernel_rfl
theorem row53_sock_normal : rowU base row53 = true := by kernel_rfl

theorem row54_claim_checked : rowCl (store.vars base) table fuel base row54 = true := by kernel_rfl
theorem row54_sock_normal : rowU base row54 = true := by kernel_rfl


end Gen.SoftDone
end Link
end Formalization
