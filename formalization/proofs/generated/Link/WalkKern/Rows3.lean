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

theorem row54_checked : rowOK (store.vars base) table fuel base row54 = true := by kernel_rfl
theorem row54_claim_checked : rowCl (store.vars base) table fuel base row54 = true := by simp only [rowCl, row54_checked, Bool.or_true]
theorem row54_sock_normal : rowU base row54 = true := by kernel_rfl

theorem row55_checked : rowOK (store.vars base) table fuel base row55 = true := by kernel_rfl
theorem row55_claim_checked : rowCl (store.vars base) table fuel base row55 = true := by simp only [rowCl, row55_checked, Bool.or_true]
theorem row55_sock_normal : rowU base row55 = true := by kernel_rfl

theorem row56_claim_checked : rowCl (store.vars base) table fuel base row56 = true := by kernel_rfl
theorem row56_sock_normal : rowU base row56 = true := by kernel_rfl

theorem row57_checked : rowOK (store.vars base) table fuel base row57 = true := by kernel_rfl
theorem row57_claim_checked : rowCl (store.vars base) table fuel base row57 = true := by simp only [rowCl, row57_checked, Bool.or_true]
theorem row57_sock_normal : rowU base row57 = true := by kernel_rfl

theorem row58_checked : rowOK (store.vars base) table fuel base row58 = true := by kernel_rfl
theorem row58_claim_checked : rowCl (store.vars base) table fuel base row58 = true := by simp only [rowCl, row58_checked, Bool.or_true]
theorem row58_sock_normal : rowU base row58 = true := by kernel_rfl

theorem row59_checked : rowOK (store.vars base) table fuel base row59 = true := by kernel_rfl
theorem row59_claim_checked : rowCl (store.vars base) table fuel base row59 = true := by simp only [rowCl, row59_checked, Bool.or_true]
theorem row59_sock_normal : rowU base row59 = true := by kernel_rfl

theorem row60_checked : rowOK (store.vars base) table fuel base row60 = true := by kernel_rfl
theorem row60_claim_checked : rowCl (store.vars base) table fuel base row60 = true := by simp only [rowCl, row60_checked, Bool.or_true]
theorem row60_sock_normal : rowU base row60 = true := by kernel_rfl

theorem row61_checked : rowOK (store.vars base) table fuel base row61 = true := by kernel_rfl
theorem row61_claim_checked : rowCl (store.vars base) table fuel base row61 = true := by simp only [rowCl, row61_checked, Bool.or_true]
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

theorem row66_checked : rowOK (store.vars base) table fuel base row66 = true := by kernel_rfl
theorem row66_claim_checked : rowCl (store.vars base) table fuel base row66 = true := by simp only [rowCl, row66_checked, Bool.or_true]
theorem row66_sock_normal : rowU base row66 = true := by kernel_rfl

theorem row67_checked : rowOK (store.vars base) table fuel base row67 = true := by kernel_rfl
theorem row67_claim_checked : rowCl (store.vars base) table fuel base row67 = true := by simp only [rowCl, row67_checked, Bool.or_true]
theorem row67_sock_normal : rowU base row67 = true := by kernel_rfl

theorem row68_claim_checked : rowCl (store.vars base) table fuel base row68 = true := by kernel_rfl
theorem row68_sock_normal : rowU base row68 = true := by kernel_rfl

theorem row69_checked : rowOK (store.vars base) table fuel base row69 = true := by kernel_rfl
theorem row69_claim_checked : rowCl (store.vars base) table fuel base row69 = true := by simp only [rowCl, row69_checked, Bool.or_true]
theorem row69_sock_normal : rowU base row69 = true := by kernel_rfl

theorem row70_claim_checked : rowCl (store.vars base) table fuel base row70 = true := by kernel_rfl
theorem row70_sock_normal : rowU base row70 = true := by kernel_rfl

theorem row71_claim_checked : rowCl (store.vars base) table fuel base row71 = true := by kernel_rfl
theorem row71_sock_normal : rowU base row71 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
