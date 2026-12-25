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

theorem row84_checked : rowOK (store.vars base) table fuel base row84 = true := by kernel_rfl
theorem row84_claim_checked : rowCl (store.vars base) table fuel base row84 = true := by simp only [rowCl, row84_checked, Bool.or_true]
theorem row84_sock_normal : rowU base row84 = true := by kernel_rfl

theorem row85_checked : rowOK (store.vars base) table fuel base row85 = true := by kernel_rfl
theorem row85_claim_checked : rowCl (store.vars base) table fuel base row85 = true := by simp only [rowCl, row85_checked, Bool.or_true]
theorem row85_sock_normal : rowU base row85 = true := by kernel_rfl

theorem row86_claim_checked : rowCl (store.vars base) table fuel base row86 = true := by kernel_rfl
theorem row86_sock_normal : rowU base row86 = true := by kernel_rfl

theorem row87_checked : rowOK (store.vars base) table fuel base row87 = true := by kernel_rfl
theorem row87_claim_checked : rowCl (store.vars base) table fuel base row87 = true := by simp only [rowCl, row87_checked, Bool.or_true]
theorem row87_sock_normal : rowU base row87 = true := by kernel_rfl

theorem row88_claim_checked : rowCl (store.vars base) table fuel base row88 = true := by kernel_rfl
theorem row88_sock_normal : rowU base row88 = true := by kernel_rfl

theorem row89_claim_checked : rowCl (store.vars base) table fuel base row89 = true := by kernel_rfl
theorem row89_sock_normal : rowU base row89 = true := by kernel_rfl

theorem row90_checked : rowOK (store.vars base) table fuel base row90 = true := by kernel_rfl
theorem row90_claim_checked : rowCl (store.vars base) table fuel base row90 = true := by simp only [rowCl, row90_checked, Bool.or_true]
theorem row90_sock_normal : rowU base row90 = true := by kernel_rfl

theorem row91_claim_checked : rowCl (store.vars base) table fuel base row91 = true := by kernel_rfl
theorem row91_sock_normal : rowU base row91 = true := by kernel_rfl

theorem row92_claim_checked : rowCl (store.vars base) table fuel base row92 = true := by kernel_rfl
theorem row92_sock_normal : rowU base row92 = true := by kernel_rfl

theorem row93_checked : rowOK (store.vars base) table fuel base row93 = true := by kernel_rfl
theorem row93_claim_checked : rowCl (store.vars base) table fuel base row93 = true := by simp only [rowCl, row93_checked, Bool.or_true]
theorem row93_sock_normal : rowU base row93 = true := by kernel_rfl

theorem row94_claim_checked : rowCl (store.vars base) table fuel base row94 = true := by kernel_rfl
theorem row94_sock_normal : rowU base row94 = true := by kernel_rfl

theorem row95_checked : rowOK (store.vars base) table fuel base row95 = true := by kernel_rfl
theorem row95_claim_checked : rowCl (store.vars base) table fuel base row95 = true := by simp only [rowCl, row95_checked, Bool.or_true]
theorem row95_sock_normal : rowU base row95 = true := by kernel_rfl

theorem row96_checked : rowOK (store.vars base) table fuel base row96 = true := by kernel_rfl
theorem row96_claim_checked : rowCl (store.vars base) table fuel base row96 = true := by simp only [rowCl, row96_checked, Bool.or_true]
theorem row96_sock_normal : rowU base row96 = true := by kernel_rfl

theorem row97_claim_checked : rowCl (store.vars base) table fuel base row97 = true := by kernel_rfl
theorem row97_sock_normal : rowU base row97 = true := by kernel_rfl


end Gen.CoerceLazy
end Link
end Formalization
