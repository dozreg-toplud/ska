import proofs.generated.Link.CoerceSoft.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-has-none/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/whole-pre/$/^0/$ s6/comp/$/whole-pre/$ s6/comp/$/whole-need/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/coerce-soft/$/^0/$ s6/comp/$/coerce-soft/$/^1/$ s6/comp/$/coerce-soft/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceSoft

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

theorem table_socks_normal : table.all (rowU base) = true := by kernel_rfl

/-- Every row with a claim passes the walk (a row without one is not walked here). -/
theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := by kernel_rfl

theorem row0_checked : rowOK (store.vars base) table fuel base row0 = true := rowOK_of_tabCl (j := 0) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row1_checked : rowOK (store.vars base) table fuel base row1 = true := rowOK_of_tabCl (j := 1) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row2_checked : rowOK (store.vars base) table fuel base row2 = true := by kernel_rfl

theorem row3_checked : rowOK (store.vars base) table fuel base row3 = true := rowOK_of_tabCl (j := 3) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row4_checked : rowOK (store.vars base) table fuel base row4 = true := rowOK_of_tabCl (j := 4) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row5_checked : rowOK (store.vars base) table fuel base row5 = true := rowOK_of_tabCl (j := 5) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row6_checked : rowOK (store.vars base) table fuel base row6 = true := rowOK_of_tabCl (j := 6) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row7_checked : rowOK (store.vars base) table fuel base row7 = true := rowOK_of_tabCl (j := 7) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := rowOK_of_tabCl (j := 8) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := rowOK_of_tabCl (j := 9) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := by kernel_rfl

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := rowOK_of_tabCl (j := 11) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := rowOK_of_tabCl (j := 12) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := rowOK_of_tabCl (j := 13) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := rowOK_of_tabCl (j := 14) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := rowOK_of_tabCl (j := 15) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := rowOK_of_tabCl (j := 16) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := rowOK_of_tabCl (j := 17) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.CoerceSoft
end Link
end Formalization
