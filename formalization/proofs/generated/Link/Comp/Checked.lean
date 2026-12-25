import proofs.generated.Link.Comp.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/insert-hop/$ s6/comp/$/emit/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Comp

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

theorem table_socks_normal : table.all (rowU base) = true := by kernel_rfl

/-- Every row with a claim passes the walk (a row without one is not walked here). -/
theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := by kernel_rfl

theorem row0_checked : rowOK (store.vars base) table fuel base row0 = true := rowOK_of_tabCl (j := 0) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row1_checked : rowOK (store.vars base) table fuel base row1 = true := rowOK_of_tabCl (j := 1) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row2_checked : rowOK (store.vars base) table fuel base row2 = true := rowOK_of_tabCl (j := 2) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row3_checked : rowOK (store.vars base) table fuel base row3 = true := rowOK_of_tabCl (j := 3) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row4_checked : rowOK (store.vars base) table fuel base row4 = true := rowOK_of_tabCl (j := 4) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row5_checked : rowOK (store.vars base) table fuel base row5 = true := by kernel_rfl

theorem row6_checked : rowOK (store.vars base) table fuel base row6 = true := rowOK_of_tabCl (j := 6) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row7_checked : rowOK (store.vars base) table fuel base row7 = true := rowOK_of_tabCl (j := 7) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := rowOK_of_tabCl (j := 8) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row9_checked : rowOK (store.vars base) table fuel base row9 = true := rowOK_of_tabCl (j := 9) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row10_checked : rowOK (store.vars base) table fuel base row10 = true := rowOK_of_tabCl (j := 10) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := rowOK_of_tabCl (j := 11) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row12_checked : rowOK (store.vars base) table fuel base row12 = true := rowOK_of_tabCl (j := 12) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row13_checked : rowOK (store.vars base) table fuel base row13 = true := by kernel_rfl

theorem row14_checked : rowOK (store.vars base) table fuel base row14 = true := by kernel_rfl

theorem row15_checked : rowOK (store.vars base) table fuel base row15 = true := rowOK_of_tabCl (j := 15) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row16_checked : rowOK (store.vars base) table fuel base row16 = true := rowOK_of_tabCl (j := 16) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row17_checked : rowOK (store.vars base) table fuel base row17 = true := by kernel_rfl

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := rowOK_of_tabCl (j := 18) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := rowOK_of_tabCl (j := 19) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := rowOK_of_tabCl (j := 20) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.Comp
end Link
end Formalization
