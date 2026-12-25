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

theorem row42_claim_checked : rowCl (store.vars base) table fuel base row42 = true := by kernel_rfl
theorem row42_sock_normal : rowU base row42 = true := by kernel_rfl

theorem row43_checked : rowOK (store.vars base) table fuel base row43 = true := by kernel_rfl
theorem row43_claim_checked : rowCl (store.vars base) table fuel base row43 = true := by simp only [rowCl, row43_checked, Bool.or_true]
theorem row43_sock_normal : rowU base row43 = true := by kernel_rfl

theorem row44_claim_checked : rowCl (store.vars base) table fuel base row44 = true := by kernel_rfl
theorem row44_sock_normal : rowU base row44 = true := by kernel_rfl

theorem row45_claim_checked : rowCl (store.vars base) table fuel base row45 = true := by kernel_rfl
theorem row45_sock_normal : rowU base row45 = true := by kernel_rfl

theorem row46_claim_checked : rowCl (store.vars base) table fuel base row46 = true := by kernel_rfl
theorem row46_sock_normal : rowU base row46 = true := by kernel_rfl

theorem row47_claim_checked : rowCl (store.vars base) table fuel base row47 = true := by kernel_rfl
theorem row47_sock_normal : rowU base row47 = true := by kernel_rfl

theorem row48_claim_checked : rowCl (store.vars base) table fuel base row48 = true := by kernel_rfl
theorem row48_sock_normal : rowU base row48 = true := by kernel_rfl

theorem row49_claim_checked : rowCl (store.vars base) table fuel base row49 = true := by kernel_rfl
theorem row49_sock_normal : rowU base row49 = true := by kernel_rfl

theorem row50_claim_checked : rowCl (store.vars base) table fuel base row50 = true := by kernel_rfl
theorem row50_sock_normal : rowU base row50 = true := by kernel_rfl

theorem row51_claim_checked : rowCl (store.vars base) table fuel base row51 = true := by kernel_rfl
theorem row51_sock_normal : rowU base row51 = true := by kernel_rfl

theorem row52_checked : rowOK (store.vars base) table fuel base row52 = true := by kernel_rfl
theorem row52_claim_checked : rowCl (store.vars base) table fuel base row52 = true := by simp only [rowCl, row52_checked, Bool.or_true]
theorem row52_sock_normal : rowU base row52 = true := by kernel_rfl

theorem row53_checked : rowOK (store.vars base) table fuel base row53 = true := by kernel_rfl
theorem row53_claim_checked : rowCl (store.vars base) table fuel base row53 = true := by simp only [rowCl, row53_checked, Bool.or_true]
theorem row53_sock_normal : rowU base row53 = true := by kernel_rfl

theorem row54_checked : rowOK (store.vars base) table fuel base row54 = true := by kernel_rfl
theorem row54_claim_checked : rowCl (store.vars base) table fuel base row54 = true := by simp only [rowCl, row54_checked, Bool.or_true]
theorem row54_sock_normal : rowU base row54 = true := by kernel_rfl

theorem row55_checked : rowOK (store.vars base) table fuel base row55 = true := by kernel_rfl
theorem row55_claim_checked : rowCl (store.vars base) table fuel base row55 = true := by simp only [rowCl, row55_checked, Bool.or_true]
theorem row55_sock_normal : rowU base row55 = true := by kernel_rfl


end Gen.CoerceLazy
end Link
end Formalization
