import proofs.generated.Link.WalkKern.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$+ s7/need-lazy/$+ s6/comp/$/add-ops/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.WalkKern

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

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := by kernel_rfl
theorem row12_claim_checked : rowCl (store.vars base) table fuel base row12 = true := by simp only [rowCl, row12_checked, Bool.or_true]
theorem row12_sock_normal : rowU base row12 = true := by kernel_rfl

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl
theorem row13_claim_checked : rowCl (store.vars base) table fuel base row13 = true := by simp only [rowCl, row13_checked, Bool.or_true]
theorem row13_sock_normal : rowU base row13 = true := by kernel_rfl

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := by kernel_rfl
theorem row14_claim_checked : rowCl (store.vars base) table fuel base row14 = true := by simp only [rowCl, row14_checked, Bool.or_true]
theorem row14_sock_normal : rowU base row14 = true := by kernel_rfl

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := by kernel_rfl
theorem row15_claim_checked : rowCl (store.vars base) table fuel base row15 = true := by simp only [rowCl, row15_checked, Bool.or_true]
theorem row15_sock_normal : rowU base row15 = true := by kernel_rfl

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := by kernel_rfl
theorem row16_claim_checked : rowCl (store.vars base) table fuel base row16 = true := by simp only [rowCl, row16_checked, Bool.or_true]
theorem row16_sock_normal : rowU base row16 = true := by kernel_rfl

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := by kernel_rfl
theorem row17_claim_checked : rowCl (store.vars base) table fuel base row17 = true := by simp only [rowCl, row17_checked, Bool.or_true]
theorem row17_sock_normal : rowU base row17 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
