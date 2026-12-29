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

theorem row24_checked : rowOK (store.vars base) table fuel base row24 = true := by kernel_rfl
theorem row24_claim_checked : rowCl (store.vars base) table fuel base row24 = true := by simp only [rowCl, row24_checked, Bool.or_true]
theorem row24_sock_normal : rowU base row24 = true := by kernel_rfl

theorem row25_checked : rowOK (store.vars base) table fuel base row25 = true := by kernel_rfl
theorem row25_claim_checked : rowCl (store.vars base) table fuel base row25 = true := by simp only [rowCl, row25_checked, Bool.or_true]
theorem row25_sock_normal : rowU base row25 = true := by kernel_rfl

theorem row26_checked : rowOK (store.vars base) table fuel base row26 = true := by kernel_rfl
theorem row26_claim_checked : rowCl (store.vars base) table fuel base row26 = true := by simp only [rowCl, row26_checked, Bool.or_true]
theorem row26_sock_normal : rowU base row26 = true := by kernel_rfl

theorem row27_claim_checked : rowCl (store.vars base) table fuel base row27 = true := by kernel_rfl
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

theorem row33_checked : rowOK (store.vars base) table fuel base row33 = true := by kernel_rfl
theorem row33_claim_checked : rowCl (store.vars base) table fuel base row33 = true := by simp only [rowCl, row33_checked, Bool.or_true]
theorem row33_sock_normal : rowU base row33 = true := by kernel_rfl

theorem row34_checked : rowOK (store.vars base) table fuel base row34 = true := by kernel_rfl
theorem row34_claim_checked : rowCl (store.vars base) table fuel base row34 = true := by simp only [rowCl, row34_checked, Bool.or_true]
theorem row34_sock_normal : rowU base row34 = true := by kernel_rfl

theorem row35_claim_checked : rowCl (store.vars base) table fuel base row35 = true := by kernel_rfl
theorem row35_sock_normal : rowU base row35 = true := by kernel_rfl


end Gen.OptimizeOnce
end Link
end Formalization
