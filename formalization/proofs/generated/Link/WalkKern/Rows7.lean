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

theorem row126_checked : rowOK (store.vars base) table fuel base row126 = true := by kernel_rfl
theorem row126_claim_checked : rowCl (store.vars base) table fuel base row126 = true := by simp only [rowCl, row126_checked, Bool.or_true]
theorem row126_sock_normal : rowU base row126 = true := by kernel_rfl

theorem row127_claim_checked : rowCl (store.vars base) table fuel base row127 = true := by kernel_rfl
theorem row127_sock_normal : rowU base row127 = true := by kernel_rfl

theorem row128_claim_checked : rowCl (store.vars base) table fuel base row128 = true := by kernel_rfl
theorem row128_sock_normal : rowU base row128 = true := by kernel_rfl

theorem row129_claim_checked : rowCl (store.vars base) table fuel base row129 = true := by kernel_rfl
theorem row129_sock_normal : rowU base row129 = true := by kernel_rfl

theorem row130_claim_checked : rowCl (store.vars base) table fuel base row130 = true := by kernel_rfl
theorem row130_sock_normal : rowU base row130 = true := by kernel_rfl

theorem row131_claim_checked : rowCl (store.vars base) table fuel base row131 = true := by kernel_rfl
theorem row131_sock_normal : rowU base row131 = true := by kernel_rfl

theorem row132_claim_checked : rowCl (store.vars base) table fuel base row132 = true := by kernel_rfl
theorem row132_sock_normal : rowU base row132 = true := by kernel_rfl

theorem row133_claim_checked : rowCl (store.vars base) table fuel base row133 = true := by kernel_rfl
theorem row133_sock_normal : rowU base row133 = true := by kernel_rfl

theorem row134_claim_checked : rowCl (store.vars base) table fuel base row134 = true := by kernel_rfl
theorem row134_sock_normal : rowU base row134 = true := by kernel_rfl

theorem row135_claim_checked : rowCl (store.vars base) table fuel base row135 = true := by kernel_rfl
theorem row135_sock_normal : rowU base row135 = true := by kernel_rfl

theorem row136_claim_checked : rowCl (store.vars base) table fuel base row136 = true := by kernel_rfl
theorem row136_sock_normal : rowU base row136 = true := by kernel_rfl

theorem row137_claim_checked : rowCl (store.vars base) table fuel base row137 = true := by kernel_rfl
theorem row137_sock_normal : rowU base row137 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
