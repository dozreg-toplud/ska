import proofs.generated.Link.OptimizeOnce.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s5/bb-topo/$/^0/$/^0/$ s5/bb-topo/$/^0/$ s5/bb-topo/$ s5/rev-cfg/$/^0/$/^0/$ s5/rev-cfg/$/^0/$ s5/rev-cfg/$ s5/remove-hops/$/^0/$/^0/$/^0/$ s5/remove-hops/$/^0/$/^0/$ s5/remove-hops/$/^0/$ s5/remove-hops/$ s5/remove-useless-branching/$/^0/$ s5/remove-useless-branching/$ s5/optimize-once/$/^0/$ s5/optimize-once/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.OptimizeOnce

open Nock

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

theorem row77_claim_checked : rowCl (store.vars base) table fuel base row77 = true := by kernel_rfl
theorem row77_sock_normal : rowU base row77 = true := by kernel_rfl

theorem row78_claim_checked : rowCl (store.vars base) table fuel base row78 = true := by kernel_rfl
theorem row78_sock_normal : rowU base row78 = true := by kernel_rfl

theorem row79_claim_checked : rowCl (store.vars base) table fuel base row79 = true := by kernel_rfl
theorem row79_sock_normal : rowU base row79 = true := by kernel_rfl

theorem row80_claim_checked : rowCl (store.vars base) table fuel base row80 = true := by kernel_rfl
theorem row80_sock_normal : rowU base row80 = true := by kernel_rfl

theorem row81_claim_checked : rowCl (store.vars base) table fuel base row81 = true := by kernel_rfl
theorem row81_sock_normal : rowU base row81 = true := by kernel_rfl

theorem row82_claim_checked : rowCl (store.vars base) table fuel base row82 = true := by kernel_rfl
theorem row82_sock_normal : rowU base row82 = true := by kernel_rfl

theorem row83_claim_checked : rowCl (store.vars base) table fuel base row83 = true := by kernel_rfl
theorem row83_sock_normal : rowU base row83 = true := by kernel_rfl


end Gen.OptimizeOnce
end Link
end Formalization
