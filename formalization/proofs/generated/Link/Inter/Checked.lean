import proofs.generated.Link.Inter.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s6/movable/$ s6/look-ord/$/^0/$/^0/$ s6/look-ord/$/^0/$ s6/looks/$ s6/look-ord/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/lax-out/$ s6/inter1-to-inter2/$ s6/sure-of/$ s6/need-to-ordered/$+ s6/uni-need-ord/$+ s6/ways-to-inter1/$+ s6/lazy-to-inter1/$ s6/laze-to-inter1/$ s6/hed-lore/$ s6/tel-lore/$ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s7/need-ordered/$ s6/need-inter2/$+ s6/inter2-fix-round/$/^0/$/^0/$ s6/inter2-fix-round/$/^0/$/^1/$ s6/inter2-fix-round/$/^0/$ s6/inter2-fix-round/$ s6/inter2-orig/$/^0/$+ s6/inter2-orig/$+ s6/inter2-collapse/$/^0/$ s6/inter2-collapse/$ s6/full-ord/$ s6/held-out/$ s6/shape-collapse/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/collapse-shape/$+ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/laze-collapse/$ s6/laze-may/$/^0/$/^0/$ s6/laze-may/$/^0/$ s6/laze-may/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Inter

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

theorem table_socks_normal : table.all (rowU base) = true := by kernel_rfl

/-- Every row with a claim passes the walk (a row without one is not walked here). -/
theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := by kernel_rfl

theorem row0_checked : rowOK (store.vars base) table fuel base row0 = true := by kernel_rfl

theorem row1_checked : rowOK (store.vars base) table fuel base row1 = true := by kernel_rfl

theorem row2_checked : rowOK (store.vars base) table fuel base row2 = true := by kernel_rfl

theorem row3_checked : rowOK (store.vars base) table fuel base row3 = true := by kernel_rfl

theorem row4_checked : rowOK (store.vars base) table fuel base row4 = true := by kernel_rfl

theorem row5_checked : rowOK (store.vars base) table fuel base row5 = true := by kernel_rfl

theorem row6_checked : rowOK (store.vars base) table fuel base row6 = true := by kernel_rfl

theorem row7_checked : rowOK (store.vars base) table fuel base row7 = true := by kernel_rfl

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := rowOK_of_tabCl (j := 8) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := by kernel_rfl

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := by kernel_rfl

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := by kernel_rfl

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := by kernel_rfl

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := by kernel_rfl

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := rowOK_of_tabCl (j := 15) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := rowOK_of_tabCl (j := 16) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := by kernel_rfl

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := by kernel_rfl

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := rowOK_of_tabCl (j := 19) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := rowOK_of_tabCl (j := 20) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row21_checked : rowOK (store.vars base) table fuel base row21 = true := rowOK_of_tabCl (j := 21) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := by kernel_rfl

theorem row23_checked : rowOK (store.vars base) table fuel base row23 = true := rowOK_of_tabCl (j := 23) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row24_checked : rowOK (store.vars base) table fuel base row24 = true := rowOK_of_tabCl (j := 24) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row25_checked : rowOK (store.vars base) table fuel base row25 = true := by kernel_rfl

theorem row26_checked : rowOK (store.vars base) table fuel base row26 = true := by kernel_rfl

theorem row27_checked : rowOK (store.vars base) table fuel base row27 = true := rowOK_of_tabCl (j := 27) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row28_checked : rowOK (store.vars base) table fuel base row28 = true := by kernel_rfl

theorem row29_checked : rowOK (store.vars base) table fuel base row29 = true := rowOK_of_tabCl (j := 29) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row30_checked : rowOK (store.vars base) table fuel base row30 = true := rowOK_of_tabCl (j := 30) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row31_checked : rowOK (store.vars base) table fuel base row31 = true := by kernel_rfl

theorem row32_checked : rowOK (store.vars base) table fuel base row32 = true := rowOK_of_tabCl (j := 32) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row33_checked : rowOK (store.vars base) table fuel base row33 = true := rowOK_of_tabCl (j := 33) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row34_checked : rowOK (store.vars base) table fuel base row34 = true := by kernel_rfl

theorem row35_checked : rowOK (store.vars base) table fuel base row35 = true := by kernel_rfl

theorem row36_checked : rowOK (store.vars base) table fuel base row36 = true := by kernel_rfl

theorem row37_checked : rowOK (store.vars base) table fuel base row37 = true := by kernel_rfl

theorem row38_checked : rowOK (store.vars base) table fuel base row38 = true := by kernel_rfl

theorem row39_checked : rowOK (store.vars base) table fuel base row39 = true := by kernel_rfl

theorem row40_checked : rowOK (store.vars base) table fuel base row40 = true := rowOK_of_tabCl (j := 40) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row41_checked : rowOK (store.vars base) table fuel base row41 = true := rowOK_of_tabCl (j := 41) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row42_checked : rowOK (store.vars base) table fuel base row42 = true := by kernel_rfl

theorem row43_checked : rowOK (store.vars base) table fuel base row43 = true := by kernel_rfl

theorem row44_checked : rowOK (store.vars base) table fuel base row44 = true := rowOK_of_tabCl (j := 44) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row45_checked : rowOK (store.vars base) table fuel base row45 = true := rowOK_of_tabCl (j := 45) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row46_checked : rowOK (store.vars base) table fuel base row46 = true := rowOK_of_tabCl (j := 46) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row47_checked : rowOK (store.vars base) table fuel base row47 = true := rowOK_of_tabCl (j := 47) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row48_checked : rowOK (store.vars base) table fuel base row48 = true := by kernel_rfl


end Gen.Inter
end Link
end Formalization
