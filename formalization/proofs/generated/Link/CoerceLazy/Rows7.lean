import proofs.generated.Link.CoerceLazy.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/gep/$ s6/comp/$/soft-look/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$ s7/sure/$ s7/lazy-ent/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/uses-up/$ s6/looks/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/comp/$/sure-require-look/$+ s6/comp/$/soft-rel/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-ask/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/axe-in-need/$/^0/$ s6/axe-in-need/$ s6/comp/$/lax-open/$/^0/$/^0/$ s6/comp/$/lax-open/$/^0/$ s6/comp/$/lax-open/$ s6/comp/$/coerce-sure/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^1/$ s6/comp/$/coerce-sure/$/^1/$ s6/comp/$/coerce-sure/$ s6/comp/$/coerce-lazy/$/^0/$ s6/comp/$/coerce-lazy/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceLazy

open Nock

theorem row98_checked : rowOK (store.vars base) table fuel base row98 = true := by kernel_rfl
theorem row98_claim_checked : rowCl (store.vars base) table fuel base row98 = true := by simp only [rowCl, row98_checked, Bool.or_true]
theorem row98_sock_normal : rowU base row98 = true := by kernel_rfl

theorem row99_claim_checked : rowCl (store.vars base) table fuel base row99 = true := by kernel_rfl
theorem row99_sock_normal : rowU base row99 = true := by kernel_rfl

theorem row100_claim_checked : rowCl (store.vars base) table fuel base row100 = true := by kernel_rfl
theorem row100_sock_normal : rowU base row100 = true := by kernel_rfl

theorem row101_claim_checked : rowCl (store.vars base) table fuel base row101 = true := by kernel_rfl
theorem row101_sock_normal : rowU base row101 = true := by kernel_rfl

theorem row102_claim_checked : rowCl (store.vars base) table fuel base row102 = true := by kernel_rfl
theorem row102_sock_normal : rowU base row102 = true := by kernel_rfl

theorem row103_claim_checked : rowCl (store.vars base) table fuel base row103 = true := by kernel_rfl
theorem row103_sock_normal : rowU base row103 = true := by kernel_rfl

theorem row104_claim_checked : rowCl (store.vars base) table fuel base row104 = true := by kernel_rfl
theorem row104_sock_normal : rowU base row104 = true := by kernel_rfl

theorem row105_claim_checked : rowCl (store.vars base) table fuel base row105 = true := by kernel_rfl
theorem row105_sock_normal : rowU base row105 = true := by kernel_rfl

theorem row106_claim_checked : rowCl (store.vars base) table fuel base row106 = true := by kernel_rfl
theorem row106_sock_normal : rowU base row106 = true := by kernel_rfl

theorem row107_claim_checked : rowCl (store.vars base) table fuel base row107 = true := by kernel_rfl
theorem row107_sock_normal : rowU base row107 = true := by kernel_rfl

theorem row108_claim_checked : rowCl (store.vars base) table fuel base row108 = true := by kernel_rfl
theorem row108_sock_normal : rowU base row108 = true := by kernel_rfl

theorem row109_claim_checked : rowCl (store.vars base) table fuel base row109 = true := by kernel_rfl
theorem row109_sock_normal : rowU base row109 = true := by kernel_rfl

theorem row110_claim_checked : rowCl (store.vars base) table fuel base row110 = true := by kernel_rfl
theorem row110_sock_normal : rowU base row110 = true := by kernel_rfl

theorem row111_claim_checked : rowCl (store.vars base) table fuel base row111 = true := by kernel_rfl
theorem row111_sock_normal : rowU base row111 = true := by kernel_rfl


end Gen.CoerceLazy
end Link
end Formalization
