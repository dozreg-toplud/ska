import proofs.generated.Link.WalkKern.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$+ s7/need-lazy/$+ s6/comp/$/add-ops/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.WalkKern

open Nock

theorem row72_claim_checked : rowCl (store.vars base) table fuel base row72 = true := by kernel_rfl
theorem row72_sock_normal : rowU base row72 = true := by kernel_rfl

theorem row73_claim_checked : rowCl (store.vars base) table fuel base row73 = true := by kernel_rfl
theorem row73_sock_normal : rowU base row73 = true := by kernel_rfl

theorem row74_claim_checked : rowCl (store.vars base) table fuel base row74 = true := by kernel_rfl
theorem row74_sock_normal : rowU base row74 = true := by kernel_rfl

theorem row75_claim_checked : rowCl (store.vars base) table fuel base row75 = true := by kernel_rfl
theorem row75_sock_normal : rowU base row75 = true := by kernel_rfl

theorem row76_claim_checked : rowCl (store.vars base) table fuel base row76 = true := by kernel_rfl
theorem row76_sock_normal : rowU base row76 = true := by kernel_rfl

theorem row77_claim_checked : rowCl (store.vars base) table fuel base row77 = true := by kernel_rfl
theorem row77_sock_normal : rowU base row77 = true := by kernel_rfl

theorem row78_checked : rowOK (store.vars base) table fuel base row78 = true := by kernel_rfl
theorem row78_claim_checked : rowCl (store.vars base) table fuel base row78 = true := by simp only [rowCl, row78_checked, Bool.or_true]
theorem row78_sock_normal : rowU base row78 = true := by kernel_rfl

theorem row79_claim_checked : rowCl (store.vars base) table fuel base row79 = true := by kernel_rfl
theorem row79_sock_normal : rowU base row79 = true := by kernel_rfl

theorem row80_checked : rowOK (store.vars base) table fuel base row80 = true := by kernel_rfl
theorem row80_claim_checked : rowCl (store.vars base) table fuel base row80 = true := by simp only [rowCl, row80_checked, Bool.or_true]
theorem row80_sock_normal : rowU base row80 = true := by kernel_rfl

theorem row81_claim_checked : rowCl (store.vars base) table fuel base row81 = true := by kernel_rfl
theorem row81_sock_normal : rowU base row81 = true := by kernel_rfl

theorem row82_checked : rowOK (store.vars base) table fuel base row82 = true := by kernel_rfl
theorem row82_claim_checked : rowCl (store.vars base) table fuel base row82 = true := by simp only [rowCl, row82_checked, Bool.or_true]
theorem row82_sock_normal : rowU base row82 = true := by kernel_rfl

theorem row83_claim_checked : rowCl (store.vars base) table fuel base row83 = true := by kernel_rfl
theorem row83_sock_normal : rowU base row83 = true := by kernel_rfl

theorem row84_claim_checked : rowCl (store.vars base) table fuel base row84 = true := by kernel_rfl
theorem row84_sock_normal : rowU base row84 = true := by kernel_rfl

theorem row85_claim_checked : rowCl (store.vars base) table fuel base row85 = true := by kernel_rfl
theorem row85_sock_normal : rowU base row85 = true := by kernel_rfl

theorem row86_claim_checked : rowCl (store.vars base) table fuel base row86 = true := by kernel_rfl
theorem row86_sock_normal : rowU base row86 = true := by kernel_rfl

theorem row87_claim_checked : rowCl (store.vars base) table fuel base row87 = true := by kernel_rfl
theorem row87_sock_normal : rowU base row87 = true := by kernel_rfl

theorem row88_checked : rowOK (store.vars base) table fuel base row88 = true := by kernel_rfl
theorem row88_claim_checked : rowCl (store.vars base) table fuel base row88 = true := by simp only [rowCl, row88_checked, Bool.or_true]
theorem row88_sock_normal : rowU base row88 = true := by kernel_rfl

theorem row89_claim_checked : rowCl (store.vars base) table fuel base row89 = true := by kernel_rfl
theorem row89_sock_normal : rowU base row89 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
