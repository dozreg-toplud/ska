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

theorem row0_checked : rowOK (store.vars base) table fuel base row0 = true := by kernel_rfl
theorem row0_claim_checked : rowCl (store.vars base) table fuel base row0 = true := by simp only [rowCl, row0_checked, Bool.or_true]
theorem row0_sock_normal : rowU base row0 = true := by kernel_rfl

theorem row1_checked : rowOK (store.vars base) table fuel base row1 = true := by kernel_rfl
theorem row1_claim_checked : rowCl (store.vars base) table fuel base row1 = true := by simp only [rowCl, row1_checked, Bool.or_true]
theorem row1_sock_normal : rowU base row1 = true := by kernel_rfl

theorem row2_checked : rowOK (store.vars base) table fuel base row2 = true := by kernel_rfl
theorem row2_claim_checked : rowCl (store.vars base) table fuel base row2 = true := by simp only [rowCl, row2_checked, Bool.or_true]
theorem row2_sock_normal : rowU base row2 = true := by kernel_rfl

theorem row3_checked : rowOK (store.vars base) table fuel base row3 = true := by kernel_rfl
theorem row3_claim_checked : rowCl (store.vars base) table fuel base row3 = true := by simp only [rowCl, row3_checked, Bool.or_true]
theorem row3_sock_normal : rowU base row3 = true := by kernel_rfl

theorem row4_checked : rowOK (store.vars base) table fuel base row4 = true := by kernel_rfl
theorem row4_claim_checked : rowCl (store.vars base) table fuel base row4 = true := by simp only [rowCl, row4_checked, Bool.or_true]
theorem row4_sock_normal : rowU base row4 = true := by kernel_rfl

theorem row5_checked : rowOK (store.vars base) table fuel base row5 = true := by kernel_rfl
theorem row5_claim_checked : rowCl (store.vars base) table fuel base row5 = true := by simp only [rowCl, row5_checked, Bool.or_true]
theorem row5_sock_normal : rowU base row5 = true := by kernel_rfl

theorem row6_checked : rowOK (store.vars base) table fuel base row6 = true := by kernel_rfl
theorem row6_claim_checked : rowCl (store.vars base) table fuel base row6 = true := by simp only [rowCl, row6_checked, Bool.or_true]
theorem row6_sock_normal : rowU base row6 = true := by kernel_rfl

theorem row7_checked : rowOK (store.vars base) table fuel base row7 = true := by kernel_rfl
theorem row7_claim_checked : rowCl (store.vars base) table fuel base row7 = true := by simp only [rowCl, row7_checked, Bool.or_true]
theorem row7_sock_normal : rowU base row7 = true := by kernel_rfl

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := by kernel_rfl
theorem row8_claim_checked : rowCl (store.vars base) table fuel base row8 = true := by simp only [rowCl, row8_checked, Bool.or_true]
theorem row8_sock_normal : rowU base row8 = true := by kernel_rfl

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := by kernel_rfl
theorem row9_claim_checked : rowCl (store.vars base) table fuel base row9 = true := by simp only [rowCl, row9_checked, Bool.or_true]
theorem row9_sock_normal : rowU base row9 = true := by kernel_rfl

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := by kernel_rfl
theorem row10_claim_checked : rowCl (store.vars base) table fuel base row10 = true := by simp only [rowCl, row10_checked, Bool.or_true]
theorem row10_sock_normal : rowU base row10 = true := by kernel_rfl

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := by kernel_rfl
theorem row11_claim_checked : rowCl (store.vars base) table fuel base row11 = true := by simp only [rowCl, row11_checked, Bool.or_true]
theorem row11_sock_normal : rowU base row11 = true := by kernel_rfl


end Gen.OptimizeOnce
end Link
end Formalization
