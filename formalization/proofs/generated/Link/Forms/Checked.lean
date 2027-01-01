import proofs.generated.Link.Forms.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s6/form-meet/$ s6/form-slot/$ s6/form-edit/$ s6/form-cap/$ s6/form-rets/$ s6/rets-form/$ s6/rets-size/$ s6/rets-trim/$ s6/form-know/$ s6/form-test/$ s6/form-of/$/^0/$ s6/form-of/$ s6/nomm-callees/$/^0/$ s6/nomm-callees/$ s6/scc-of/$ s6/rets-scc/$/^0/$/^0/$ s6/rets-scc/$/^0/$ s6/inlined/$/^0/$ s6/rets-scc/$/^2/$ s6/rets-scc/$/^3/$/^0/$ s6/rets-scc/$/^3/$/^1/$ s6/rets-scc/$/^3/$ s6/rets-scc/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Forms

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

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := rowOK_of_tabCl (j := 9) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := rowOK_of_tabCl (j := 10) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := by kernel_rfl

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := by kernel_rfl

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := rowOK_of_tabCl (j := 14) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := rowOK_of_tabCl (j := 15) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := by kernel_rfl

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := by kernel_rfl

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := by kernel_rfl

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := rowOK_of_tabCl (j := 19) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := rowOK_of_tabCl (j := 20) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row21_checked : rowOK (store.vars base) table fuel base row21 = true := rowOK_of_tabCl (j := 21) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := rowOK_of_tabCl (j := 22) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.Forms
end Link
end Formalization
