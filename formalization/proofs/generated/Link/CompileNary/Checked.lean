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

theorem row167_checked : rowOK (store.vars base) table fuel base row167 = true := rowOK_of_tabCl (j := 167) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row212_checked : rowOK (store.vars base) table fuel base row212 = true := by kernel_rfl

theorem row214_checked : rowOK (store.vars base) table fuel base row214 = true := by kernel_rfl

theorem row215_checked : rowOK (store.vars base) table fuel base row215 = true := by kernel_rfl

theorem row217_checked : rowOK (store.vars base) table fuel base row217 = true := rowOK_of_tabCl (j := 217) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row218_checked : rowOK (store.vars base) table fuel base row218 = true := rowOK_of_tabCl (j := 218) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row221_checked : rowOK (store.vars base) table fuel base row221 = true := rowOK_of_tabCl (j := 221) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row242_checked : rowOK (store.vars base) table fuel base row242 = true := by kernel_rfl

theorem row246_checked : rowOK (store.vars base) table fuel base row246 = true := rowOK_of_tabCl (j := 246) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row251_checked : rowOK (store.vars base) table fuel base row251 = true := rowOK_of_tabCl (j := 251) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row252_checked : rowOK (store.vars base) table fuel base row252 = true := rowOK_of_tabCl (j := 252) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row253_checked : rowOK (store.vars base) table fuel base row253 = true := by kernel_rfl

theorem row260_checked : rowOK (store.vars base) table fuel base row260 = true := by kernel_rfl

theorem row265_checked : rowOK (store.vars base) table fuel base row265 = true := by kernel_rfl

theorem row280_checked : rowOK (store.vars base) table fuel base row280 = true := rowOK_of_tabCl (j := 280) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row294_checked : rowOK (store.vars base) table fuel base row294 = true := rowOK_of_tabCl (j := 294) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row295_checked : rowOK (store.vars base) table fuel base row295 = true := by kernel_rfl

theorem row296_checked : rowOK (store.vars base) table fuel base row296 = true := rowOK_of_tabCl (j := 296) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row314_checked : rowOK (store.vars base) table fuel base row314 = true := by kernel_rfl

theorem row384_checked : rowOK (store.vars base) table fuel base row384 = true := by kernel_rfl

theorem row385_checked : rowOK (store.vars base) table fuel base row385 = true := by kernel_rfl

theorem row386_checked : rowOK (store.vars base) table fuel base row386 = true := by kernel_rfl

theorem row387_checked : rowOK (store.vars base) table fuel base row387 = true := rowOK_of_tabCl (j := 387) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row389_checked : rowOK (store.vars base) table fuel base row389 = true := by kernel_rfl

theorem row395_checked : rowOK (store.vars base) table fuel base row395 = true := by kernel_rfl

theorem row397_checked : rowOK (store.vars base) table fuel base row397 = true := by kernel_rfl

theorem row403_checked : rowOK (store.vars base) table fuel base row403 = true := by kernel_rfl

theorem row405_checked : rowOK (store.vars base) table fuel base row405 = true := by kernel_rfl

theorem row406_checked : rowOK (store.vars base) table fuel base row406 = true := rowOK_of_tabCl (j := 406) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row407_checked : rowOK (store.vars base) table fuel base row407 = true := by kernel_rfl

theorem row409_checked : rowOK (store.vars base) table fuel base row409 = true := rowOK_of_tabCl (j := 409) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row410_checked : rowOK (store.vars base) table fuel base row410 = true := by kernel_rfl

theorem row426_checked : rowOK (store.vars base) table fuel base row426 = true := rowOK_of_tabCl (j := 426) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row429_checked : rowOK (store.vars base) table fuel base row429 = true := rowOK_of_tabCl (j := 429) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row436_checked : rowOK (store.vars base) table fuel base row436 = true := by kernel_rfl

theorem row437_checked : rowOK (store.vars base) table fuel base row437 = true := by kernel_rfl

theorem row442_checked : rowOK (store.vars base) table fuel base row442 = true := rowOK_of_tabCl (j := 442) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row443_checked : rowOK (store.vars base) table fuel base row443 = true := rowOK_of_tabCl (j := 443) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row444_checked : rowOK (store.vars base) table fuel base row444 = true := rowOK_of_tabCl (j := 444) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row445_checked : rowOK (store.vars base) table fuel base row445 = true := rowOK_of_tabCl (j := 445) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row451_checked : rowOK (store.vars base) table fuel base row451 = true := by kernel_rfl

theorem row452_checked : rowOK (store.vars base) table fuel base row452 = true := by kernel_rfl

theorem row460_checked : rowOK (store.vars base) table fuel base row460 = true := rowOK_of_tabCl (j := 460) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row468_checked : rowOK (store.vars base) table fuel base row468 = true := by kernel_rfl

theorem row495_checked : rowOK (store.vars base) table fuel base row495 = true := by kernel_rfl

theorem row496_checked : rowOK (store.vars base) table fuel base row496 = true := rowOK_of_tabCl (j := 496) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row504_checked : rowOK (store.vars base) table fuel base row504 = true := rowOK_of_tabCl (j := 504) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row511_checked : rowOK (store.vars base) table fuel base row511 = true := rowOK_of_tabCl (j := 511) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.CompileNary
end Link
end Formalization
