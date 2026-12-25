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

theorem row66_checked : rowOK (store.vars base) table fuel base row66 = true := by kernel_rfl
theorem row66_claim_checked : rowCl (store.vars base) table fuel base row66 = true := by simp only [rowCl, row66_checked, Bool.or_true]
theorem row66_sock_normal : rowU base row66 = true := by kernel_rfl

theorem row67_claim_checked : rowCl (store.vars base) table fuel base row67 = true := by kernel_rfl
theorem row67_sock_normal : rowU base row67 = true := by kernel_rfl

theorem row68_claim_checked : rowCl (store.vars base) table fuel base row68 = true := by kernel_rfl
theorem row68_sock_normal : rowU base row68 = true := by kernel_rfl

theorem row69_claim_checked : rowCl (store.vars base) table fuel base row69 = true := by kernel_rfl
theorem row69_sock_normal : rowU base row69 = true := by kernel_rfl

theorem row70_claim_checked : rowCl (store.vars base) table fuel base row70 = true := by kernel_rfl
theorem row70_sock_normal : rowU base row70 = true := by kernel_rfl

theorem row71_claim_checked : rowCl (store.vars base) table fuel base row71 = true := by kernel_rfl
theorem row71_sock_normal : rowU base row71 = true := by kernel_rfl

theorem row72_claim_checked : rowCl (store.vars base) table fuel base row72 = true := by kernel_rfl
theorem row72_sock_normal : rowU base row72 = true := by kernel_rfl

theorem row73_claim_checked : rowCl (store.vars base) table fuel base row73 = true := by kernel_rfl
theorem row73_sock_normal : rowU base row73 = true := by kernel_rfl

theorem row74_claim_checked : rowCl (store.vars base) table fuel base row74 = true := by kernel_rfl
theorem row74_sock_normal : rowU base row74 = true := by kernel_rfl

theorem row75_claim_checked : rowCl (store.vars base) table fuel base row75 = true := by kernel_rfl
theorem row75_sock_normal : rowU base row75 = true := by kernel_rfl

theorem row76_claim_checked : rowCl (store.vars base) table fuel base row76 = true := by kernel_rfl
theorem row76_sock_normal : rowU base row76 = true := by kernel_rfl


end Gen.SoftDone
end Link
end Formalization
