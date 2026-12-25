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

theorem row36_checked : rowOK (store.vars base) table fuel base row36 = true := by kernel_rfl
theorem row36_claim_checked : rowCl (store.vars base) table fuel base row36 = true := by simp only [rowCl, row36_checked, Bool.or_true]
theorem row36_sock_normal : rowU base row36 = true := by kernel_rfl

theorem row37_checked : rowOK (store.vars base) table fuel base row37 = true := by kernel_rfl
theorem row37_claim_checked : rowCl (store.vars base) table fuel base row37 = true := by simp only [rowCl, row37_checked, Bool.or_true]
theorem row37_sock_normal : rowU base row37 = true := by kernel_rfl

theorem row38_claim_checked : rowCl (store.vars base) table fuel base row38 = true := by kernel_rfl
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

theorem row42_checked : rowOK (store.vars base) table fuel base row42 = true := by kernel_rfl
theorem row42_claim_checked : rowCl (store.vars base) table fuel base row42 = true := by simp only [rowCl, row42_checked, Bool.or_true]
theorem row42_sock_normal : rowU base row42 = true := by kernel_rfl

theorem row43_checked : rowOK (store.vars base) table fuel base row43 = true := by kernel_rfl
theorem row43_claim_checked : rowCl (store.vars base) table fuel base row43 = true := by simp only [rowCl, row43_checked, Bool.or_true]
theorem row43_sock_normal : rowU base row43 = true := by kernel_rfl

theorem row44_checked : rowOK (store.vars base) table fuel base row44 = true := by kernel_rfl
theorem row44_claim_checked : rowCl (store.vars base) table fuel base row44 = true := by simp only [rowCl, row44_checked, Bool.or_true]
theorem row44_sock_normal : rowU base row44 = true := by kernel_rfl

theorem row45_checked : rowOK (store.vars base) table fuel base row45 = true := by kernel_rfl
theorem row45_claim_checked : rowCl (store.vars base) table fuel base row45 = true := by simp only [rowCl, row45_checked, Bool.or_true]
theorem row45_sock_normal : rowU base row45 = true := by kernel_rfl

theorem row46_checked : rowOK (store.vars base) table fuel base row46 = true := by kernel_rfl
theorem row46_claim_checked : rowCl (store.vars base) table fuel base row46 = true := by simp only [rowCl, row46_checked, Bool.or_true]
theorem row46_sock_normal : rowU base row46 = true := by kernel_rfl

theorem row47_checked : rowOK (store.vars base) table fuel base row47 = true := by kernel_rfl
theorem row47_claim_checked : rowCl (store.vars base) table fuel base row47 = true := by simp only [rowCl, row47_checked, Bool.or_true]
theorem row47_sock_normal : rowU base row47 = true := by kernel_rfl

theorem row48_checked : rowOK (store.vars base) table fuel base row48 = true := by kernel_rfl
theorem row48_claim_checked : rowCl (store.vars base) table fuel base row48 = true := by simp only [rowCl, row48_checked, Bool.or_true]
theorem row48_sock_normal : rowU base row48 = true := by kernel_rfl

theorem row49_checked : rowOK (store.vars base) table fuel base row49 = true := by kernel_rfl
theorem row49_claim_checked : rowCl (store.vars base) table fuel base row49 = true := by simp only [rowCl, row49_checked, Bool.or_true]
theorem row49_sock_normal : rowU base row49 = true := by kernel_rfl

theorem row50_checked : rowOK (store.vars base) table fuel base row50 = true := by kernel_rfl
theorem row50_claim_checked : rowCl (store.vars base) table fuel base row50 = true := by simp only [rowCl, row50_checked, Bool.or_true]
theorem row50_sock_normal : rowU base row50 = true := by kernel_rfl

theorem row51_checked : rowOK (store.vars base) table fuel base row51 = true := by kernel_rfl
theorem row51_claim_checked : rowCl (store.vars base) table fuel base row51 = true := by simp only [rowCl, row51_checked, Bool.or_true]
theorem row51_sock_normal : rowU base row51 = true := by kernel_rfl

theorem row52_checked : rowOK (store.vars base) table fuel base row52 = true := by kernel_rfl
theorem row52_claim_checked : rowCl (store.vars base) table fuel base row52 = true := by simp only [rowCl, row52_checked, Bool.or_true]
theorem row52_sock_normal : rowU base row52 = true := by kernel_rfl

theorem row53_checked : rowOK (store.vars base) table fuel base row53 = true := by kernel_rfl
theorem row53_claim_checked : rowCl (store.vars base) table fuel base row53 = true := by simp only [rowCl, row53_checked, Bool.or_true]
theorem row53_sock_normal : rowU base row53 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
