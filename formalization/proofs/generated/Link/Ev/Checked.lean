import proofs.generated.Link.Ev.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s8/ev/last/$ s15/xeb/$ s8/ev/bat/$ s8/ev/built/$/^0/$+ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$+ s8/ev/has/$ s8/ev/slot/$/^0/$+ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$+ s8/ev/wide/$ s8/ev/edit/$/^0/$+ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$+ s8/chain-cape/$/^0/$+ s8/chain-cape/$+ s8/ev/code/$/^0/$+ s8/ev/code/$+ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$+ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$+ s8/ev/jet/$/^1/$+ s8/ev/jet/$+ s8/ev/peak/$ s8/ev/sock-of/$+ s8/ev/spring-of/$+ s8/ev-bat/$ s8/ev/go/$+ s8/ev/eval/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Ev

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

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := by kernel_rfl

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := by kernel_rfl

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := by kernel_rfl

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := by kernel_rfl

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := by kernel_rfl

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := by kernel_rfl

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := by kernel_rfl

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := by kernel_rfl

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := by kernel_rfl

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := by kernel_rfl

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := by kernel_rfl

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := by kernel_rfl

theorem row21_checked : rowOK (store.vars base) table fuel base row21 = true := by kernel_rfl

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := by kernel_rfl

theorem row23_checked : rowOK (store.vars base) table fuel base row23 = true := by kernel_rfl

theorem row24_checked : rowOK (store.vars base) table fuel base row24 = true := by kernel_rfl

theorem row25_checked : rowOK (store.vars base) table fuel base row25 = true := by kernel_rfl

theorem row26_checked : rowOK (store.vars base) table fuel base row26 = true := by kernel_rfl

theorem row27_checked : rowOK (store.vars base) table fuel base row27 = true := by kernel_rfl

theorem row28_checked : rowOK (store.vars base) table fuel base row28 = true := rowOK_of_tabCl (j := 28) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row29_checked : rowOK (store.vars base) table fuel base row29 = true := rowOK_of_tabCl (j := 29) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row30_checked : rowOK (store.vars base) table fuel base row30 = true := by kernel_rfl

theorem row31_checked : rowOK (store.vars base) table fuel base row31 = true := by kernel_rfl

theorem row32_checked : rowOK (store.vars base) table fuel base row32 = true := by kernel_rfl

theorem row33_checked : rowOK (store.vars base) table fuel base row33 = true := by kernel_rfl

theorem row34_checked : rowOK (store.vars base) table fuel base row34 = true := rowOK_of_tabCl (j := 34) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row35_checked : rowOK (store.vars base) table fuel base row35 = true := rowOK_of_tabCl (j := 35) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row40_checked : rowOK (store.vars base) table fuel base row40 = true := by kernel_rfl

theorem row41_checked : rowOK (store.vars base) table fuel base row41 = true := by kernel_rfl

theorem row43_checked : rowOK (store.vars base) table fuel base row43 = true := by kernel_rfl

theorem row44_checked : rowOK (store.vars base) table fuel base row44 = true := by kernel_rfl

theorem row46_checked : rowOK (store.vars base) table fuel base row46 = true := by kernel_rfl

theorem row47_checked : rowOK (store.vars base) table fuel base row47 = true := by kernel_rfl


end Gen.Ev
end Link
end Formalization
