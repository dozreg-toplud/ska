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

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := by kernel_rfl
theorem row12_claim_checked : rowCl (store.vars base) table fuel base row12 = true := by simp only [rowCl, row12_checked, Bool.or_true]
theorem row12_sock_normal : rowU base row12 = true := by kernel_rfl

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl
theorem row13_claim_checked : rowCl (store.vars base) table fuel base row13 = true := by simp only [rowCl, row13_checked, Bool.or_true]
theorem row13_sock_normal : rowU base row13 = true := by kernel_rfl

theorem row14_claim_checked : rowCl (store.vars base) table fuel base row14 = true := by kernel_rfl
theorem row14_sock_normal : rowU base row14 = true := by kernel_rfl

theorem row15_claim_checked : rowCl (store.vars base) table fuel base row15 = true := by kernel_rfl
theorem row15_sock_normal : rowU base row15 = true := by kernel_rfl

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := by kernel_rfl
theorem row16_claim_checked : rowCl (store.vars base) table fuel base row16 = true := by simp only [rowCl, row16_checked, Bool.or_true]
theorem row16_sock_normal : rowU base row16 = true := by kernel_rfl

theorem row17_claim_checked : rowCl (store.vars base) table fuel base row17 = true := by kernel_rfl
theorem row17_sock_normal : rowU base row17 = true := by kernel_rfl

theorem row18_claim_checked : rowCl (store.vars base) table fuel base row18 = true := by kernel_rfl
theorem row18_sock_normal : rowU base row18 = true := by kernel_rfl

theorem row19_claim_checked : rowCl (store.vars base) table fuel base row19 = true := by kernel_rfl
theorem row19_sock_normal : rowU base row19 = true := by kernel_rfl

theorem row20_claim_checked : rowCl (store.vars base) table fuel base row20 = true := by kernel_rfl
theorem row20_sock_normal : rowU base row20 = true := by kernel_rfl

theorem row21_checked : rowOK (store.vars base) table fuel base row21 = true := by kernel_rfl
theorem row21_claim_checked : rowCl (store.vars base) table fuel base row21 = true := by simp only [rowCl, row21_checked, Bool.or_true]
theorem row21_sock_normal : rowU base row21 = true := by kernel_rfl

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := by kernel_rfl
theorem row22_claim_checked : rowCl (store.vars base) table fuel base row22 = true := by simp only [rowCl, row22_checked, Bool.or_true]
theorem row22_sock_normal : rowU base row22 = true := by kernel_rfl

theorem row23_checked : rowOK (store.vars base) table fuel base row23 = true := by kernel_rfl
theorem row23_claim_checked : rowCl (store.vars base) table fuel base row23 = true := by simp only [rowCl, row23_checked, Bool.or_true]
theorem row23_sock_normal : rowU base row23 = true := by kernel_rfl


end Gen.OptimizeOnce
end Link
end Formalization
