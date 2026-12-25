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

theorem row90_checked : rowOK (store.vars base) table fuel base row90 = true := by kernel_rfl
theorem row90_claim_checked : rowCl (store.vars base) table fuel base row90 = true := by simp only [rowCl, row90_checked, Bool.or_true]
theorem row90_sock_normal : rowU base row90 = true := by kernel_rfl

theorem row91_checked : rowOK (store.vars base) table fuel base row91 = true := by kernel_rfl
theorem row91_claim_checked : rowCl (store.vars base) table fuel base row91 = true := by simp only [rowCl, row91_checked, Bool.or_true]
theorem row91_sock_normal : rowU base row91 = true := by kernel_rfl

theorem row92_checked : rowOK (store.vars base) table fuel base row92 = true := by kernel_rfl
theorem row92_claim_checked : rowCl (store.vars base) table fuel base row92 = true := by simp only [rowCl, row92_checked, Bool.or_true]
theorem row92_sock_normal : rowU base row92 = true := by kernel_rfl

theorem row93_checked : rowOK (store.vars base) table fuel base row93 = true := by kernel_rfl
theorem row93_claim_checked : rowCl (store.vars base) table fuel base row93 = true := by simp only [rowCl, row93_checked, Bool.or_true]
theorem row93_sock_normal : rowU base row93 = true := by kernel_rfl

theorem row94_checked : rowOK (store.vars base) table fuel base row94 = true := by kernel_rfl
theorem row94_claim_checked : rowCl (store.vars base) table fuel base row94 = true := by simp only [rowCl, row94_checked, Bool.or_true]
theorem row94_sock_normal : rowU base row94 = true := by kernel_rfl

theorem row95_claim_checked : rowCl (store.vars base) table fuel base row95 = true := by kernel_rfl
theorem row95_sock_normal : rowU base row95 = true := by kernel_rfl

theorem row96_checked : rowOK (store.vars base) table fuel base row96 = true := by kernel_rfl
theorem row96_claim_checked : rowCl (store.vars base) table fuel base row96 = true := by simp only [rowCl, row96_checked, Bool.or_true]
theorem row96_sock_normal : rowU base row96 = true := by kernel_rfl

theorem row97_checked : rowOK (store.vars base) table fuel base row97 = true := by kernel_rfl
theorem row97_claim_checked : rowCl (store.vars base) table fuel base row97 = true := by simp only [rowCl, row97_checked, Bool.or_true]
theorem row97_sock_normal : rowU base row97 = true := by kernel_rfl

theorem row98_claim_checked : rowCl (store.vars base) table fuel base row98 = true := by kernel_rfl
theorem row98_sock_normal : rowU base row98 = true := by kernel_rfl

theorem row99_claim_checked : rowCl (store.vars base) table fuel base row99 = true := by kernel_rfl
theorem row99_sock_normal : rowU base row99 = true := by kernel_rfl

theorem row100_checked : rowOK (store.vars base) table fuel base row100 = true := by kernel_rfl
theorem row100_claim_checked : rowCl (store.vars base) table fuel base row100 = true := by simp only [rowCl, row100_checked, Bool.or_true]
theorem row100_sock_normal : rowU base row100 = true := by kernel_rfl

theorem row101_checked : rowOK (store.vars base) table fuel base row101 = true := by kernel_rfl
theorem row101_claim_checked : rowCl (store.vars base) table fuel base row101 = true := by simp only [rowCl, row101_checked, Bool.or_true]
theorem row101_sock_normal : rowU base row101 = true := by kernel_rfl

theorem row102_checked : rowOK (store.vars base) table fuel base row102 = true := by kernel_rfl
theorem row102_claim_checked : rowCl (store.vars base) table fuel base row102 = true := by simp only [rowCl, row102_checked, Bool.or_true]
theorem row102_sock_normal : rowU base row102 = true := by kernel_rfl

theorem row103_checked : rowOK (store.vars base) table fuel base row103 = true := by kernel_rfl
theorem row103_claim_checked : rowCl (store.vars base) table fuel base row103 = true := by simp only [rowCl, row103_checked, Bool.or_true]
theorem row103_sock_normal : rowU base row103 = true := by kernel_rfl

theorem row104_claim_checked : rowCl (store.vars base) table fuel base row104 = true := by kernel_rfl
theorem row104_sock_normal : rowU base row104 = true := by kernel_rfl

theorem row105_claim_checked : rowCl (store.vars base) table fuel base row105 = true := by kernel_rfl
theorem row105_sock_normal : rowU base row105 = true := by kernel_rfl

theorem row106_claim_checked : rowCl (store.vars base) table fuel base row106 = true := by kernel_rfl
theorem row106_sock_normal : rowU base row106 = true := by kernel_rfl

theorem row107_claim_checked : rowCl (store.vars base) table fuel base row107 = true := by kernel_rfl
theorem row107_sock_normal : rowU base row107 = true := by kernel_rfl


end Gen.WalkKern
end Link
end Formalization
