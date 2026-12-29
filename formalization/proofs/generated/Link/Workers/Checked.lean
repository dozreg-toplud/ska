import proofs.generated.Link.Workers.Table

/-
The checks of this table, each by the kernel running the checker: `table_socks_normal` (every row has a normal sock over the
store), `table_claims_checked` or `table_checked` (the rows pass the checker) and `rowN_checked` for the rows of the listed arms.
Arms: s3/compiled-mono/$+ s3/compiled-nary/$+ s3/workers/$+ s3/workers/$/^0/$+ s3/workers/$/^0/$/^0/$+ s3/workers/$/^0/$/^1/$+ s6/compile-body/$+ s6/compile-body/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Workers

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

theorem row184_checked : rowOK (store.vars base) table fuel base row184 = true := rowOK_of_tabCl (j := 184) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row212_checked : rowOK (store.vars base) table fuel base row212 = true := by kernel_rfl

theorem row214_checked : rowOK (store.vars base) table fuel base row214 = true := by kernel_rfl

theorem row215_checked : rowOK (store.vars base) table fuel base row215 = true := by kernel_rfl

theorem row217_checked : rowOK (store.vars base) table fuel base row217 = true := rowOK_of_tabCl (j := 217) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row218_checked : rowOK (store.vars base) table fuel base row218 = true := rowOK_of_tabCl (j := 218) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row223_checked : rowOK (store.vars base) table fuel base row223 = true := rowOK_of_tabCl (j := 223) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row234_checked : rowOK (store.vars base) table fuel base row234 = true := by kernel_rfl

theorem row246_checked : rowOK (store.vars base) table fuel base row246 = true := rowOK_of_tabCl (j := 246) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row251_checked : rowOK (store.vars base) table fuel base row251 = true := rowOK_of_tabCl (j := 251) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row252_checked : rowOK (store.vars base) table fuel base row252 = true := by kernel_rfl

theorem row253_checked : rowOK (store.vars base) table fuel base row253 = true := rowOK_of_tabCl (j := 253) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row260_checked : rowOK (store.vars base) table fuel base row260 = true := by kernel_rfl

theorem row268_checked : rowOK (store.vars base) table fuel base row268 = true := by kernel_rfl

theorem row292_checked : rowOK (store.vars base) table fuel base row292 = true := rowOK_of_tabCl (j := 292) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row305_checked : rowOK (store.vars base) table fuel base row305 = true := rowOK_of_tabCl (j := 305) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row306_checked : rowOK (store.vars base) table fuel base row306 = true := rowOK_of_tabCl (j := 306) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row307_checked : rowOK (store.vars base) table fuel base row307 = true := by kernel_rfl

theorem row314_checked : rowOK (store.vars base) table fuel base row314 = true := by kernel_rfl

theorem row384_checked : rowOK (store.vars base) table fuel base row384 = true := by kernel_rfl

theorem row385_checked : rowOK (store.vars base) table fuel base row385 = true := by kernel_rfl

theorem row386_checked : rowOK (store.vars base) table fuel base row386 = true := by kernel_rfl

theorem row387_checked : rowOK (store.vars base) table fuel base row387 = true := rowOK_of_tabCl (j := 387) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row388_checked : rowOK (store.vars base) table fuel base row388 = true := by kernel_rfl

theorem row395_checked : rowOK (store.vars base) table fuel base row395 = true := by kernel_rfl

theorem row397_checked : rowOK (store.vars base) table fuel base row397 = true := by kernel_rfl

theorem row398_checked : rowOK (store.vars base) table fuel base row398 = true := rowOK_of_tabCl (j := 398) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row399_checked : rowOK (store.vars base) table fuel base row399 = true := by kernel_rfl

theorem row401_checked : rowOK (store.vars base) table fuel base row401 = true := rowOK_of_tabCl (j := 401) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row402_checked : rowOK (store.vars base) table fuel base row402 = true := by kernel_rfl

theorem row403_checked : rowOK (store.vars base) table fuel base row403 = true := by kernel_rfl

theorem row407_checked : rowOK (store.vars base) table fuel base row407 = true := by kernel_rfl

theorem row425_checked : rowOK (store.vars base) table fuel base row425 = true := rowOK_of_tabCl (j := 425) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row428_checked : rowOK (store.vars base) table fuel base row428 = true := rowOK_of_tabCl (j := 428) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row433_checked : rowOK (store.vars base) table fuel base row433 = true := by kernel_rfl

theorem row435_checked : rowOK (store.vars base) table fuel base row435 = true := by kernel_rfl

theorem row445_checked : rowOK (store.vars base) table fuel base row445 = true := rowOK_of_tabCl (j := 445) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row446_checked : rowOK (store.vars base) table fuel base row446 = true := rowOK_of_tabCl (j := 446) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row447_checked : rowOK (store.vars base) table fuel base row447 = true := rowOK_of_tabCl (j := 447) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row448_checked : rowOK (store.vars base) table fuel base row448 = true := rowOK_of_tabCl (j := 448) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row452_checked : rowOK (store.vars base) table fuel base row452 = true := by kernel_rfl

theorem row453_checked : rowOK (store.vars base) table fuel base row453 = true := by kernel_rfl

theorem row459_checked : rowOK (store.vars base) table fuel base row459 = true := rowOK_of_tabCl (j := 459) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row471_checked : rowOK (store.vars base) table fuel base row471 = true := by kernel_rfl

theorem row494_checked : rowOK (store.vars base) table fuel base row494 = true := rowOK_of_tabCl (j := 494) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row495_checked : rowOK (store.vars base) table fuel base row495 = true := by kernel_rfl

theorem row497_checked : rowOK (store.vars base) table fuel base row497 = true := rowOK_of_tabCl (j := 497) table_claims_checked (by kernel_rfl) (by kernel_rfl)

theorem row510_checked : rowOK (store.vars base) table fuel base row510 = true := rowOK_of_tabCl (j := 510) table_claims_checked (by kernel_rfl) (by kernel_rfl)


end Gen.Workers
end Link
end Formalization
