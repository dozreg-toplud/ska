import proofs.generated.Link.CompileNary.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s3/compiled-mono/$+ s3/compiled-nary/$+ s3/compile-nary/$+ s3/compile-nary/$/^0/$+ s3/compile-nary/$/^0/$/^0/$+ s3/compile-nary/$/^0/$/^1/$+ s6/compile-body/$+ s6/compile-body/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CompileNary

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

theorem row4_checked : rowOK (store.vars base) table fuel base row4 = true := rowOK_of_tabCl (j := 4) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row5_checked : rowOK (store.vars base) table fuel base row5 = true := rowOK_of_tabCl (j := 5) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row6_checked : rowOK (store.vars base) table fuel base row6 = true := by kernel_rfl

theorem row7_checked : rowOK (store.vars base) table fuel base row7 = true := rowOK_of_tabCl (j := 7) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row8_checked : rowOK (store.vars base) table fuel base row8 = true := by kernel_rfl

theorem row76_checked : rowOK (store.vars base) table fuel base row76 = true := by kernel_rfl

theorem row77_checked : rowOK (store.vars base) table fuel base row77 = true := rowOK_of_tabCl (j := 77) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row93_checked : rowOK (store.vars base) table fuel base row93 = true := rowOK_of_tabCl (j := 93) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row112_checked : rowOK (store.vars base) table fuel base row112 = true := by kernel_rfl

theorem row158_checked : rowOK (store.vars base) table fuel base row158 = true := rowOK_of_tabCl (j := 158) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row212_checked : rowOK (store.vars base) table fuel base row212 = true := by kernel_rfl

theorem row214_checked : rowOK (store.vars base) table fuel base row214 = true := by kernel_rfl

theorem row215_checked : rowOK (store.vars base) table fuel base row215 = true := by kernel_rfl

theorem row217_checked : rowOK (store.vars base) table fuel base row217 = true := rowOK_of_tabCl (j := 217) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row218_checked : rowOK (store.vars base) table fuel base row218 = true := rowOK_of_tabCl (j := 218) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row219_checked : rowOK (store.vars base) table fuel base row219 = true := rowOK_of_tabCl (j := 219) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row234_checked : rowOK (store.vars base) table fuel base row234 = true := by kernel_rfl

theorem row246_checked : rowOK (store.vars base) table fuel base row246 = true := rowOK_of_tabCl (j := 246) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row251_checked : rowOK (store.vars base) table fuel base row251 = true := rowOK_of_tabCl (j := 251) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row252_checked : rowOK (store.vars base) table fuel base row252 = true := by kernel_rfl

theorem row253_checked : rowOK (store.vars base) table fuel base row253 = true := rowOK_of_tabCl (j := 253) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row260_checked : rowOK (store.vars base) table fuel base row260 = true := by kernel_rfl

theorem row261_checked : rowOK (store.vars base) table fuel base row261 = true := by kernel_rfl

theorem row282_checked : rowOK (store.vars base) table fuel base row282 = true := rowOK_of_tabCl (j := 282) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row284_checked : rowOK (store.vars base) table fuel base row284 = true := rowOK_of_tabCl (j := 284) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row285_checked : rowOK (store.vars base) table fuel base row285 = true := by kernel_rfl

theorem row286_checked : rowOK (store.vars base) table fuel base row286 = true := rowOK_of_tabCl (j := 286) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row314_checked : rowOK (store.vars base) table fuel base row314 = true := by kernel_rfl

theorem row384_checked : rowOK (store.vars base) table fuel base row384 = true := by kernel_rfl

theorem row385_checked : rowOK (store.vars base) table fuel base row385 = true := by kernel_rfl

theorem row386_checked : rowOK (store.vars base) table fuel base row386 = true := by kernel_rfl

theorem row387_checked : rowOK (store.vars base) table fuel base row387 = true := rowOK_of_tabCl (j := 387) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row389_checked : rowOK (store.vars base) table fuel base row389 = true := by kernel_rfl

theorem row395_checked : rowOK (store.vars base) table fuel base row395 = true := by kernel_rfl

theorem row396_checked : rowOK (store.vars base) table fuel base row396 = true := by kernel_rfl

theorem row397_checked : rowOK (store.vars base) table fuel base row397 = true := rowOK_of_tabCl (j := 397) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row400_checked : rowOK (store.vars base) table fuel base row400 = true := rowOK_of_tabCl (j := 400) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row401_checked : rowOK (store.vars base) table fuel base row401 = true := by kernel_rfl

theorem row402_checked : rowOK (store.vars base) table fuel base row402 = true := by kernel_rfl

theorem row403_checked : rowOK (store.vars base) table fuel base row403 = true := by kernel_rfl

theorem row404_checked : rowOK (store.vars base) table fuel base row404 = true := by kernel_rfl

theorem row426_checked : rowOK (store.vars base) table fuel base row426 = true := rowOK_of_tabCl (j := 426) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row429_checked : rowOK (store.vars base) table fuel base row429 = true := rowOK_of_tabCl (j := 429) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row434_checked : rowOK (store.vars base) table fuel base row434 = true := by kernel_rfl

theorem row438_checked : rowOK (store.vars base) table fuel base row438 = true := by kernel_rfl

theorem row441_checked : rowOK (store.vars base) table fuel base row441 = true := by kernel_rfl

theorem row442_checked : rowOK (store.vars base) table fuel base row442 = true := by kernel_rfl

theorem row444_checked : rowOK (store.vars base) table fuel base row444 = true := rowOK_of_tabCl (j := 444) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row445_checked : rowOK (store.vars base) table fuel base row445 = true := rowOK_of_tabCl (j := 445) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row446_checked : rowOK (store.vars base) table fuel base row446 = true := rowOK_of_tabCl (j := 446) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row447_checked : rowOK (store.vars base) table fuel base row447 = true := rowOK_of_tabCl (j := 447) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row460_checked : rowOK (store.vars base) table fuel base row460 = true := rowOK_of_tabCl (j := 460) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row463_checked : rowOK (store.vars base) table fuel base row463 = true := by kernel_rfl

theorem row495_checked : rowOK (store.vars base) table fuel base row495 = true := by kernel_rfl

theorem row496_checked : rowOK (store.vars base) table fuel base row496 = true := rowOK_of_tabCl (j := 496) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row499_checked : rowOK (store.vars base) table fuel base row499 = true := rowOK_of_tabCl (j := 499) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row511_checked : rowOK (store.vars base) table fuel base row511 = true := rowOK_of_tabCl (j := 511) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.CompileNary
end Link
end Formalization
