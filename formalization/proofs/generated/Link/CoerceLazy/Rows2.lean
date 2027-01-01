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

theorem row28_checked : rowOK (store.vars base) table fuel base row28 = true := by kernel_rfl
theorem row28_claim_checked : rowCl (store.vars base) table fuel base row28 = true := by simp only [rowCl, row28_checked, Bool.or_true]
theorem row28_sock_normal : rowU base row28 = true := by kernel_rfl

theorem row29_checked : rowOK (store.vars base) table fuel base row29 = true := by kernel_rfl
theorem row29_claim_checked : rowCl (store.vars base) table fuel base row29 = true := by simp only [rowCl, row29_checked, Bool.or_true]
theorem row29_sock_normal : rowU base row29 = true := by kernel_rfl

theorem row30_checked : rowOK (store.vars base) table fuel base row30 = true := by kernel_rfl
theorem row30_claim_checked : rowCl (store.vars base) table fuel base row30 = true := by simp only [rowCl, row30_checked, Bool.or_true]
theorem row30_sock_normal : rowU base row30 = true := by kernel_rfl

theorem row31_checked : rowOK (store.vars base) table fuel base row31 = true := by kernel_rfl
theorem row31_claim_checked : rowCl (store.vars base) table fuel base row31 = true := by simp only [rowCl, row31_checked, Bool.or_true]
theorem row31_sock_normal : rowU base row31 = true := by kernel_rfl

theorem row32_checked : rowOK (store.vars base) table fuel base row32 = true := by kernel_rfl
theorem row32_claim_checked : rowCl (store.vars base) table fuel base row32 = true := by simp only [rowCl, row32_checked, Bool.or_true]
theorem row32_sock_normal : rowU base row32 = true := by kernel_rfl

theorem row33_checked : rowOK (store.vars base) table fuel base row33 = true := by kernel_rfl
theorem row33_claim_checked : rowCl (store.vars base) table fuel base row33 = true := by simp only [rowCl, row33_checked, Bool.or_true]
theorem row33_sock_normal : rowU base row33 = true := by kernel_rfl

theorem row34_checked : rowOK (store.vars base) table fuel base row34 = true := by kernel_rfl
theorem row34_claim_checked : rowCl (store.vars base) table fuel base row34 = true := by simp only [rowCl, row34_checked, Bool.or_true]
theorem row34_sock_normal : rowU base row34 = true := by kernel_rfl

theorem row35_checked : rowOK (store.vars base) table fuel base row35 = true := by kernel_rfl
theorem row35_claim_checked : rowCl (store.vars base) table fuel base row35 = true := by simp only [rowCl, row35_checked, Bool.or_true]
theorem row35_sock_normal : rowU base row35 = true := by kernel_rfl

theorem row36_checked : rowOK (store.vars base) table fuel base row36 = true := by kernel_rfl
theorem row36_claim_checked : rowCl (store.vars base) table fuel base row36 = true := by simp only [rowCl, row36_checked, Bool.or_true]
theorem row36_sock_normal : rowU base row36 = true := by kernel_rfl

theorem row37_checked : rowOK (store.vars base) table fuel base row37 = true := by kernel_rfl
theorem row37_claim_checked : rowCl (store.vars base) table fuel base row37 = true := by simp only [rowCl, row37_checked, Bool.or_true]
theorem row37_sock_normal : rowU base row37 = true := by kernel_rfl

theorem row38_checked : rowOK (store.vars base) table fuel base row38 = true := by kernel_rfl
theorem row38_claim_checked : rowCl (store.vars base) table fuel base row38 = true := by simp only [rowCl, row38_checked, Bool.or_true]
theorem row38_sock_normal : rowU base row38 = true := by kernel_rfl

theorem row39_checked : rowOK (store.vars base) table fuel base row39 = true := by kernel_rfl
theorem row39_claim_checked : rowCl (store.vars base) table fuel base row39 = true := by simp only [rowCl, row39_checked, Bool.or_true]
theorem row39_sock_normal : rowU base row39 = true := by kernel_rfl

theorem row40_checked : rowOK (store.vars base) table fuel base row40 = true := by kernel_rfl
theorem row40_claim_checked : rowCl (store.vars base) table fuel base row40 = true := by simp only [rowCl, row40_checked, Bool.or_true]
theorem row40_sock_normal : rowU base row40 = true := by kernel_rfl

theorem row41_checked : rowOK (store.vars base) table fuel base row41 = true := by kernel_rfl
theorem row41_claim_checked : rowCl (store.vars base) table fuel base row41 = true := by simp only [rowCl, row41_checked, Bool.or_true]
theorem row41_sock_normal : rowU base row41 = true := by kernel_rfl


end Gen.CoerceLazy
end Link
end Formalization
