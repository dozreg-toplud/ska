import proofs.generated.Link.Alias.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s7/jmp/$+ s7/pole/$+ s5/alias/$/^0/rn/$ s5/alias/$/^0/join-reg/$ s5/alias/$/^0/param-info/$/^0/$ s5/alias/$/^0/param-info/$ s5/alias/$/^0/join-info/$/^0/$ s5/alias/$/^0/join-info/$ s5/alias/$/^0/join-imms/$/^0/$ s5/alias/$/^0/join-imms/$ s5/alias/$/^0/$/^0/$ s5/alias/$/^0/$/^1/$ s5/alias/$/^0/$/^2/$ s5/alias/$/^0/$/^9/$ s5/alias/$/^0/$/^10/$ s5/alias/$/^0/$/^11/$/^0/$ s5/alias/$/^0/$/^11/$ s5/alias/$/^0/$/^12/$/^3/$ s5/alias/$/^0/$/^12/$/^4/$ s5/alias/$/^0/$/^12/$ s5/alias/$/^0/$+ s5/alias/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Alias

open Nock

theorem row36_claim_checked : rowCl (store.vars base) table fuel base row36 = true := by kernel_rfl
theorem row36_sock_normal : rowU base row36 = true := by kernel_rfl

theorem row37_claim_checked : rowCl (store.vars base) table fuel base row37 = true := by kernel_rfl
theorem row37_sock_normal : rowU base row37 = true := by kernel_rfl

theorem row38_claim_checked : rowCl (store.vars base) table fuel base row38 = true := by kernel_rfl
theorem row38_sock_normal : rowU base row38 = true := by kernel_rfl

theorem row39_claim_checked : rowCl (store.vars base) table fuel base row39 = true := by kernel_rfl
theorem row39_sock_normal : rowU base row39 = true := by kernel_rfl

theorem row40_claim_checked : rowCl (store.vars base) table fuel base row40 = true := by kernel_rfl
theorem row40_sock_normal : rowU base row40 = true := by kernel_rfl

theorem row41_claim_checked : rowCl (store.vars base) table fuel base row41 = true := by kernel_rfl
theorem row41_sock_normal : rowU base row41 = true := by kernel_rfl

theorem row42_claim_checked : rowCl (store.vars base) table fuel base row42 = true := by kernel_rfl
theorem row42_sock_normal : rowU base row42 = true := by kernel_rfl

theorem row43_claim_checked : rowCl (store.vars base) table fuel base row43 = true := by kernel_rfl
theorem row43_sock_normal : rowU base row43 = true := by kernel_rfl

theorem row44_claim_checked : rowCl (store.vars base) table fuel base row44 = true := by kernel_rfl
theorem row44_sock_normal : rowU base row44 = true := by kernel_rfl


end Gen.Alias
end Link
end Formalization
