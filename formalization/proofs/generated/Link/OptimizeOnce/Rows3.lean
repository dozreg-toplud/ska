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

theorem row36_checked : rowOK (store.vars base) table fuel base row36 = true := by kernel_rfl
theorem row36_claim_checked : rowCl (store.vars base) table fuel base row36 = true := by simp only [rowCl, row36_checked, Bool.or_true]
theorem row36_sock_normal : rowU base row36 = true := by kernel_rfl

theorem row37_checked : rowOK (store.vars base) table fuel base row37 = true := by kernel_rfl
theorem row37_claim_checked : rowCl (store.vars base) table fuel base row37 = true := by simp only [rowCl, row37_checked, Bool.or_true]
theorem row37_sock_normal : rowU base row37 = true := by kernel_rfl

theorem row38_claim_checked : rowCl (store.vars base) table fuel base row38 = true := by kernel_rfl
theorem row38_sock_normal : rowU base row38 = true := by kernel_rfl

theorem row39_checked : rowOK (store.vars base) table fuel base row39 = true := by kernel_rfl
theorem row39_claim_checked : rowCl (store.vars base) table fuel base row39 = true := by simp only [rowCl, row39_checked, Bool.or_true]
theorem row39_sock_normal : rowU base row39 = true := by kernel_rfl

theorem row40_claim_checked : rowCl (store.vars base) table fuel base row40 = true := by kernel_rfl
theorem row40_sock_normal : rowU base row40 = true := by kernel_rfl

theorem row41_claim_checked : rowCl (store.vars base) table fuel base row41 = true := by kernel_rfl
theorem row41_sock_normal : rowU base row41 = true := by kernel_rfl

theorem row42_checked : rowOK (store.vars base) table fuel base row42 = true := by kernel_rfl
theorem row42_claim_checked : rowCl (store.vars base) table fuel base row42 = true := by simp only [rowCl, row42_checked, Bool.or_true]
theorem row42_sock_normal : rowU base row42 = true := by kernel_rfl

theorem row43_claim_checked : rowCl (store.vars base) table fuel base row43 = true := by kernel_rfl
theorem row43_sock_normal : rowU base row43 = true := by kernel_rfl

theorem row44_claim_checked : rowCl (store.vars base) table fuel base row44 = true := by kernel_rfl
theorem row44_sock_normal : rowU base row44 = true := by kernel_rfl

theorem row45_claim_checked : rowCl (store.vars base) table fuel base row45 = true := by kernel_rfl
theorem row45_sock_normal : rowU base row45 = true := by kernel_rfl

theorem row46_checked : rowOK (store.vars base) table fuel base row46 = true := by kernel_rfl
theorem row46_claim_checked : rowCl (store.vars base) table fuel base row46 = true := by simp only [rowCl, row46_checked, Bool.or_true]
theorem row46_sock_normal : rowU base row46 = true := by kernel_rfl

theorem row47_checked : rowOK (store.vars base) table fuel base row47 = true := by kernel_rfl
theorem row47_claim_checked : rowCl (store.vars base) table fuel base row47 = true := by simp only [rowCl, row47_checked, Bool.or_true]
theorem row47_sock_normal : rowU base row47 = true := by kernel_rfl


end Gen.OptimizeOnce
end Link
end Formalization
