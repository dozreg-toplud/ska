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

theorem row96_checked : rowOK (store.vars base) table fuel base row96 = true := rowOK_of_tabCl (j := 96) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row112_checked : rowOK (store.vars base) table fuel base row112 = true := by kernel_rfl

theorem row162_checked : rowOK (store.vars base) table fuel base row162 = true := rowOK_of_tabCl (j := 162) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row212_checked : rowOK (store.vars base) table fuel base row212 = true := by kernel_rfl

theorem row214_checked : rowOK (store.vars base) table fuel base row214 = true := by kernel_rfl

theorem row215_checked : rowOK (store.vars base) table fuel base row215 = true := by kernel_rfl

theorem row217_checked : rowOK (store.vars base) table fuel base row217 = true := rowOK_of_tabCl (j := 217) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row218_checked : rowOK (store.vars base) table fuel base row218 = true := rowOK_of_tabCl (j := 218) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row222_checked : rowOK (store.vars base) table fuel base row222 = true := rowOK_of_tabCl (j := 222) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row239_checked : rowOK (store.vars base) table fuel base row239 = true := by kernel_rfl

theorem row246_checked : rowOK (store.vars base) table fuel base row246 = true := rowOK_of_tabCl (j := 246) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row247_checked : rowOK (store.vars base) table fuel base row247 = true := rowOK_of_tabCl (j := 247) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row248_checked : rowOK (store.vars base) table fuel base row248 = true := by kernel_rfl

theorem row249_checked : rowOK (store.vars base) table fuel base row249 = true := rowOK_of_tabCl (j := 249) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row260_checked : rowOK (store.vars base) table fuel base row260 = true := by kernel_rfl

theorem row276_checked : rowOK (store.vars base) table fuel base row276 = true := by kernel_rfl

theorem row281_checked : rowOK (store.vars base) table fuel base row281 = true := rowOK_of_tabCl (j := 281) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row289_checked : rowOK (store.vars base) table fuel base row289 = true := rowOK_of_tabCl (j := 289) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row290_checked : rowOK (store.vars base) table fuel base row290 = true := rowOK_of_tabCl (j := 290) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row291_checked : rowOK (store.vars base) table fuel base row291 = true := by kernel_rfl

theorem row314_checked : rowOK (store.vars base) table fuel base row314 = true := by kernel_rfl

theorem row384_checked : rowOK (store.vars base) table fuel base row384 = true := by kernel_rfl

theorem row385_checked : rowOK (store.vars base) table fuel base row385 = true := by kernel_rfl

theorem row386_checked : rowOK (store.vars base) table fuel base row386 = true := by kernel_rfl

theorem row387_checked : rowOK (store.vars base) table fuel base row387 = true := rowOK_of_tabCl (j := 387) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row389_checked : rowOK (store.vars base) table fuel base row389 = true := by kernel_rfl

theorem row395_checked : rowOK (store.vars base) table fuel base row395 = true := by kernel_rfl

theorem row402_checked : rowOK (store.vars base) table fuel base row402 = true := by kernel_rfl

theorem row403_checked : rowOK (store.vars base) table fuel base row403 = true := rowOK_of_tabCl (j := 403) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row404_checked : rowOK (store.vars base) table fuel base row404 = true := by kernel_rfl

theorem row406_checked : rowOK (store.vars base) table fuel base row406 = true := by kernel_rfl

theorem row408_checked : rowOK (store.vars base) table fuel base row408 = true := rowOK_of_tabCl (j := 408) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row409_checked : rowOK (store.vars base) table fuel base row409 = true := by kernel_rfl

theorem row410_checked : rowOK (store.vars base) table fuel base row410 = true := by kernel_rfl

theorem row419_checked : rowOK (store.vars base) table fuel base row419 = true := rowOK_of_tabCl (j := 419) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row422_checked : rowOK (store.vars base) table fuel base row422 = true := rowOK_of_tabCl (j := 422) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row431_checked : rowOK (store.vars base) table fuel base row431 = true := by kernel_rfl

theorem row438_checked : rowOK (store.vars base) table fuel base row438 = true := by kernel_rfl

theorem row443_checked : rowOK (store.vars base) table fuel base row443 = true := rowOK_of_tabCl (j := 443) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row444_checked : rowOK (store.vars base) table fuel base row444 = true := rowOK_of_tabCl (j := 444) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row445_checked : rowOK (store.vars base) table fuel base row445 = true := rowOK_of_tabCl (j := 445) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row446_checked : rowOK (store.vars base) table fuel base row446 = true := rowOK_of_tabCl (j := 446) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row447_checked : rowOK (store.vars base) table fuel base row447 = true := by kernel_rfl

theorem row448_checked : rowOK (store.vars base) table fuel base row448 = true := by kernel_rfl

theorem row459_checked : rowOK (store.vars base) table fuel base row459 = true := rowOK_of_tabCl (j := 459) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row462_checked : rowOK (store.vars base) table fuel base row462 = true := by kernel_rfl

theorem row494_checked : rowOK (store.vars base) table fuel base row494 = true := by kernel_rfl

theorem row495_checked : rowOK (store.vars base) table fuel base row495 = true := rowOK_of_tabCl (j := 495) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row499_checked : rowOK (store.vars base) table fuel base row499 = true := rowOK_of_tabCl (j := 499) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row510_checked : rowOK (store.vars base) table fuel base row510 = true := rowOK_of_tabCl (j := 510) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.CompileNary
end Link
end Formalization
