import proofs.generated.Link.RunShape.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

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

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := by kernel_rfl
theorem row18_claim_checked : rowCl (store.vars base) table fuel base row18 = true := by simp only [rowCl, row18_checked, Bool.or_true]
theorem row18_sock_normal : rowU base row18 = true := by kernel_rfl

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := by kernel_rfl
theorem row19_claim_checked : rowCl (store.vars base) table fuel base row19 = true := by simp only [rowCl, row19_checked, Bool.or_true]
theorem row19_sock_normal : rowU base row19 = true := by kernel_rfl

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := by kernel_rfl
theorem row20_claim_checked : rowCl (store.vars base) table fuel base row20 = true := by simp only [rowCl, row20_checked, Bool.or_true]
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


end Gen.RunShape
end Link
end Formalization
