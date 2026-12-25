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

theorem row108_claim_checked : rowCl (store.vars base) table fuel base row108 = true := by kernel_rfl
theorem row108_sock_normal : rowU base row108 = true := by kernel_rfl

theorem row109_checked : rowOK (store.vars base) table fuel base row109 = true := by kernel_rfl
theorem row109_claim_checked : rowCl (store.vars base) table fuel base row109 = true := by simp only [rowCl, row109_checked, Bool.or_true]
theorem row109_sock_normal : rowU base row109 = true := by kernel_rfl

theorem row110_claim_checked : rowCl (store.vars base) table fuel base row110 = true := by kernel_rfl
theorem row110_sock_normal : rowU base row110 = true := by kernel_rfl

theorem row111_claim_checked : rowCl (store.vars base) table fuel base row111 = true := by kernel_rfl
theorem row111_sock_normal : rowU base row111 = true := by kernel_rfl

theorem row112_checked : rowOK (store.vars base) table fuel base row112 = true := by kernel_rfl
theorem row112_claim_checked : rowCl (store.vars base) table fuel base row112 = true := by simp only [rowCl, row112_checked, Bool.or_true]
theorem row112_sock_normal : rowU base row112 = true := by kernel_rfl

theorem row113_checked : rowOK (store.vars base) table fuel base row113 = true := by kernel_rfl
theorem row113_claim_checked : rowCl (store.vars base) table fuel base row113 = true := by simp only [rowCl, row113_checked, Bool.or_true]
theorem row113_sock_normal : rowU base row113 = true := by kernel_rfl

theorem row114_claim_checked : rowCl (store.vars base) table fuel base row114 = true := by kernel_rfl
theorem row114_sock_normal : rowU base row114 = true := by kernel_rfl

theorem row115_claim_checked : rowCl (store.vars base) table fuel base row115 = true := by kernel_rfl
theorem row115_sock_normal : rowU base row115 = true := by kernel_rfl

theorem row116_claim_checked : rowCl (store.vars base) table fuel base row116 = true := by kernel_rfl
theorem row116_sock_normal : rowU base row116 = true := by kernel_rfl

theorem row117_checked : rowOK (store.vars base) table fuel base row117 = true := by kernel_rfl
theorem row117_claim_checked : rowCl (store.vars base) table fuel base row117 = true := by simp only [rowCl, row117_checked, Bool.or_true]
theorem row117_sock_normal : rowU base row117 = true := by kernel_rfl

theorem row118_checked : rowOK (store.vars base) table fuel base row118 = true := by kernel_rfl
theorem row118_claim_checked : rowCl (store.vars base) table fuel base row118 = true := by simp only [rowCl, row118_checked, Bool.or_true]
theorem row118_sock_normal : rowU base row118 = true := by kernel_rfl

theorem row119_checked : rowOK (store.vars base) table fuel base row119 = true := by kernel_rfl
theorem row119_claim_checked : rowCl (store.vars base) table fuel base row119 = true := by simp only [rowCl, row119_checked, Bool.or_true]
theorem row119_sock_normal : rowU base row119 = true := by kernel_rfl

theorem row120_claim_checked : rowCl (store.vars base) table fuel base row120 = true := by kernel_rfl
theorem row120_sock_normal : rowU base row120 = true := by kernel_rfl

theorem row121_claim_checked : rowCl (store.vars base) table fuel base row121 = true := by kernel_rfl
theorem row121_sock_normal : rowU base row121 = true := by kernel_rfl

theorem row122_checked : rowOK (store.vars base) table fuel base row122 = true := by kernel_rfl
theorem row122_claim_checked : rowCl (store.vars base) table fuel base row122 = true := by simp only [rowCl, row122_checked, Bool.or_true]
theorem row122_sock_normal : rowU base row122 = true := by kernel_rfl

theorem row123_checked : rowOK (store.vars base) table fuel base row123 = true := by kernel_rfl
theorem row123_claim_checked : rowCl (store.vars base) table fuel base row123 = true := by simp only [rowCl, row123_checked, Bool.or_true]
theorem row123_sock_normal : rowU base row123 = true := by kernel_rfl

theorem row124_claim_checked : rowCl (store.vars base) table fuel base row124 = true := by kernel_rfl
theorem row124_sock_normal : rowU base row124 = true := by kernel_rfl

theorem row125_claim_checked : rowCl (store.vars base) table fuel base row125 = true := by kernel_rfl
theorem row125_sock_normal : rowU base row125 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
