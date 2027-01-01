import proofs.generated.Link.NeedOrdRegs.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s6/hed-lore/$ s6/tel-lore/$ s6/uni-need-ord/$+ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s6/msg-need-ord-kept/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

theorem table_socks_normal : table.all (rowU base) = true := by kernel_rfl

/-- Every row with a claim passes the walk (a row without one is not walked here). -/
theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := by kernel_rfl

theorem row0_checked : rowOK (store.vars base) table fuel base row0 = true := rowOK_of_tabCl (j := 0) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row1_checked : rowOK (store.vars base) table fuel base row1 = true := rowOK_of_tabCl (j := 1) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row2_checked : rowOK (store.vars base) table fuel base row2 = true := by kernel_rfl

theorem row3_checked : rowOK (store.vars base) table fuel base row3 = true := by kernel_rfl

theorem row4_checked : rowOK (store.vars base) table fuel base row4 = true := by kernel_rfl

theorem row5_checked : rowOK (store.vars base) table fuel base row5 = true := by kernel_rfl

theorem row6_checked : rowOK (store.vars base) table fuel base row6 = true := rowOK_of_tabCl (j := 6) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row7_checked : rowOK (store.vars base) table fuel base row7 = true := by kernel_rfl

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := by kernel_rfl

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := rowOK_of_tabCl (j := 9) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := rowOK_of_tabCl (j := 10) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := rowOK_of_tabCl (j := 11) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := rowOK_of_tabCl (j := 12) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.NeedOrdRegs
end Link
end Formalization
