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

theorem row84_claim_checked : rowCl (store.vars base) table fuel base row84 = true := by kernel_rfl
theorem row84_sock_normal : rowU base row84 = true := by kernel_rfl

theorem row85_claim_checked : rowCl (store.vars base) table fuel base row85 = true := by kernel_rfl
theorem row85_sock_normal : rowU base row85 = true := by kernel_rfl

theorem row86_claim_checked : rowCl (store.vars base) table fuel base row86 = true := by kernel_rfl
theorem row86_sock_normal : rowU base row86 = true := by kernel_rfl

theorem row87_claim_checked : rowCl (store.vars base) table fuel base row87 = true := by kernel_rfl
theorem row87_sock_normal : rowU base row87 = true := by kernel_rfl

theorem row88_claim_checked : rowCl (store.vars base) table fuel base row88 = true := by kernel_rfl
theorem row88_sock_normal : rowU base row88 = true := by kernel_rfl

theorem row89_claim_checked : rowCl (store.vars base) table fuel base row89 = true := by kernel_rfl
theorem row89_sock_normal : rowU base row89 = true := by kernel_rfl

theorem row90_claim_checked : rowCl (store.vars base) table fuel base row90 = true := by kernel_rfl
theorem row90_sock_normal : rowU base row90 = true := by kernel_rfl

theorem row91_claim_checked : rowCl (store.vars base) table fuel base row91 = true := by kernel_rfl
theorem row91_sock_normal : rowU base row91 = true := by kernel_rfl

theorem row92_claim_checked : rowCl (store.vars base) table fuel base row92 = true := by kernel_rfl
theorem row92_sock_normal : rowU base row92 = true := by kernel_rfl

theorem row93_claim_checked : rowCl (store.vars base) table fuel base row93 = true := by kernel_rfl
theorem row93_sock_normal : rowU base row93 = true := by kernel_rfl


end Gen.SoftDone
end Link
end Formalization
