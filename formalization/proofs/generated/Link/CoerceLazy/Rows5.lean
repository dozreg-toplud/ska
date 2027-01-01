import proofs.generated.Link.CoerceLazy.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/gep/$ s6/comp/$/soft-look/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$ s7/sure/$ s7/lazy-ent/$ s6/comp/$/add-ops/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/uses-up/$ s6/looks/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/comp/$/sure-require-look/$+ s6/comp/$/soft-rel/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-ask/$ s6/axe-in-less-cape/$/^0/$ s6/axe-in-less-cape/$ s6/axe-in-need/$/^0/$ s6/axe-in-need/$ s6/comp/$/lax-open/$/^0/$/^0/$ s6/comp/$/lax-open/$/^0/$ s6/comp/$/lax-open/$ s6/comp/$/whole-need/$ s6/comp/$/whole-pre/$/^0/$ s6/comp/$/whole-pre/$ s6/comp/$/coerce-sure/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^0/$ s6/comp/$/coerce-sure/$/^1/$/^1/$ s6/comp/$/coerce-sure/$/^1/$ s6/comp/$/coerce-sure/$ s6/comp/$/coerce-lazy/$/^0/$ s6/comp/$/coerce-lazy/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceLazy

open Nock

theorem row70_claim_checked : rowCl (store.vars base) table fuel base row70 = true := by kernel_rfl
theorem row70_sock_normal : rowU base row70 = true := by kernel_rfl

theorem row71_checked : rowOK (store.vars base) table fuel base row71 = true := by kernel_rfl
theorem row71_claim_checked : rowCl (store.vars base) table fuel base row71 = true := by simp only [rowCl, row71_checked, Bool.or_true]
theorem row71_sock_normal : rowU base row71 = true := by kernel_rfl

theorem row72_claim_checked : rowCl (store.vars base) table fuel base row72 = true := by kernel_rfl
theorem row72_sock_normal : rowU base row72 = true := by kernel_rfl

theorem row73_checked : rowOK (store.vars base) table fuel base row73 = true := by kernel_rfl
theorem row73_claim_checked : rowCl (store.vars base) table fuel base row73 = true := by simp only [rowCl, row73_checked, Bool.or_true]
theorem row73_sock_normal : rowU base row73 = true := by kernel_rfl

theorem row74_checked : rowOK (store.vars base) table fuel base row74 = true := by kernel_rfl
theorem row74_claim_checked : rowCl (store.vars base) table fuel base row74 = true := by simp only [rowCl, row74_checked, Bool.or_true]
theorem row74_sock_normal : rowU base row74 = true := by kernel_rfl

theorem row75_checked : rowOK (store.vars base) table fuel base row75 = true := by kernel_rfl
theorem row75_claim_checked : rowCl (store.vars base) table fuel base row75 = true := by simp only [rowCl, row75_checked, Bool.or_true]
theorem row75_sock_normal : rowU base row75 = true := by kernel_rfl

theorem row76_checked : rowOK (store.vars base) table fuel base row76 = true := by kernel_rfl
theorem row76_claim_checked : rowCl (store.vars base) table fuel base row76 = true := by simp only [rowCl, row76_checked, Bool.or_true]
theorem row76_sock_normal : rowU base row76 = true := by kernel_rfl

theorem row77_checked : rowOK (store.vars base) table fuel base row77 = true := by kernel_rfl
theorem row77_claim_checked : rowCl (store.vars base) table fuel base row77 = true := by simp only [rowCl, row77_checked, Bool.or_true]
theorem row77_sock_normal : rowU base row77 = true := by kernel_rfl

theorem row78_checked : rowOK (store.vars base) table fuel base row78 = true := by kernel_rfl
theorem row78_claim_checked : rowCl (store.vars base) table fuel base row78 = true := by simp only [rowCl, row78_checked, Bool.or_true]
theorem row78_sock_normal : rowU base row78 = true := by kernel_rfl

theorem row79_claim_checked : rowCl (store.vars base) table fuel base row79 = true := by kernel_rfl
theorem row79_sock_normal : rowU base row79 = true := by kernel_rfl

theorem row80_claim_checked : rowCl (store.vars base) table fuel base row80 = true := by kernel_rfl
theorem row80_sock_normal : rowU base row80 = true := by kernel_rfl

theorem row81_claim_checked : rowCl (store.vars base) table fuel base row81 = true := by kernel_rfl
theorem row81_sock_normal : rowU base row81 = true := by kernel_rfl

theorem row82_claim_checked : rowCl (store.vars base) table fuel base row82 = true := by kernel_rfl
theorem row82_sock_normal : rowU base row82 = true := by kernel_rfl

theorem row83_claim_checked : rowCl (store.vars base) table fuel base row83 = true := by kernel_rfl
theorem row83_sock_normal : rowU base row83 = true := by kernel_rfl


end Gen.CoerceLazy
end Link
end Formalization
