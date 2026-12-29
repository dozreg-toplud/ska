import proofs.generated.Link.SoftDone.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/comp/$/soft-done/^0/$ s6/comp/$/soft-done (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftDone

open Nock

theorem row55_checked : rowOK (store.vars base) table fuel base row55 = true := by kernel_rfl
theorem row55_claim_checked : rowCl (store.vars base) table fuel base row55 = true := by simp only [rowCl, row55_checked, Bool.or_true]
theorem row55_sock_normal : rowU base row55 = true := by kernel_rfl

theorem row56_checked : rowOK (store.vars base) table fuel base row56 = true := by kernel_rfl
theorem row56_claim_checked : rowCl (store.vars base) table fuel base row56 = true := by simp only [rowCl, row56_checked, Bool.or_true]
theorem row56_sock_normal : rowU base row56 = true := by kernel_rfl

theorem row57_checked : rowOK (store.vars base) table fuel base row57 = true := by kernel_rfl
theorem row57_claim_checked : rowCl (store.vars base) table fuel base row57 = true := by simp only [rowCl, row57_checked, Bool.or_true]
theorem row57_sock_normal : rowU base row57 = true := by kernel_rfl

theorem row58_checked : rowOK (store.vars base) table fuel base row58 = true := by kernel_rfl
theorem row58_claim_checked : rowCl (store.vars base) table fuel base row58 = true := by simp only [rowCl, row58_checked, Bool.or_true]
theorem row58_sock_normal : rowU base row58 = true := by kernel_rfl

theorem row59_claim_checked : rowCl (store.vars base) table fuel base row59 = true := by kernel_rfl
theorem row59_sock_normal : rowU base row59 = true := by kernel_rfl

theorem row60_checked : rowOK (store.vars base) table fuel base row60 = true := by kernel_rfl
theorem row60_claim_checked : rowCl (store.vars base) table fuel base row60 = true := by simp only [rowCl, row60_checked, Bool.or_true]
theorem row60_sock_normal : rowU base row60 = true := by kernel_rfl

theorem row61_claim_checked : rowCl (store.vars base) table fuel base row61 = true := by kernel_rfl
theorem row61_sock_normal : rowU base row61 = true := by kernel_rfl

theorem row62_claim_checked : rowCl (store.vars base) table fuel base row62 = true := by kernel_rfl
theorem row62_sock_normal : rowU base row62 = true := by kernel_rfl

theorem row63_checked : rowOK (store.vars base) table fuel base row63 = true := by kernel_rfl
theorem row63_claim_checked : rowCl (store.vars base) table fuel base row63 = true := by simp only [rowCl, row63_checked, Bool.or_true]
theorem row63_sock_normal : rowU base row63 = true := by kernel_rfl

theorem row64_claim_checked : rowCl (store.vars base) table fuel base row64 = true := by kernel_rfl
theorem row64_sock_normal : rowU base row64 = true := by kernel_rfl

theorem row65_checked : rowOK (store.vars base) table fuel base row65 = true := by kernel_rfl
theorem row65_claim_checked : rowCl (store.vars base) table fuel base row65 = true := by simp only [rowCl, row65_checked, Bool.or_true]
theorem row65_sock_normal : rowU base row65 = true := by kernel_rfl


end Gen.SoftDone
end Link
end Formalization
