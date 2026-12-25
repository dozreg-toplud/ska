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

theorem row18_checked : rowOK (store.vars base) table fuel base row18 = true := by kernel_rfl
theorem row18_claim_checked : rowCl (store.vars base) table fuel base row18 = true := by simp only [rowCl, row18_checked, Bool.or_true]
theorem row18_sock_normal : rowU base row18 = true := by kernel_rfl

theorem row19_checked : rowOK (store.vars base) table fuel base row19 = true := by kernel_rfl
theorem row19_claim_checked : rowCl (store.vars base) table fuel base row19 = true := by simp only [rowCl, row19_checked, Bool.or_true]
theorem row19_sock_normal : rowU base row19 = true := by kernel_rfl

theorem row20_checked : rowOK (store.vars base) table fuel base row20 = true := by kernel_rfl
theorem row20_claim_checked : rowCl (store.vars base) table fuel base row20 = true := by simp only [rowCl, row20_checked, Bool.or_true]
theorem row20_sock_normal : rowU base row20 = true := by kernel_rfl

theorem row21_checked : rowOK (store.vars base) table fuel base row21 = true := by kernel_rfl
theorem row21_claim_checked : rowCl (store.vars base) table fuel base row21 = true := by simp only [rowCl, row21_checked, Bool.or_true]
theorem row21_sock_normal : rowU base row21 = true := by kernel_rfl

theorem row22_checked : rowOK (store.vars base) table fuel base row22 = true := by kernel_rfl
theorem row22_claim_checked : rowCl (store.vars base) table fuel base row22 = true := by simp only [rowCl, row22_checked, Bool.or_true]
theorem row22_sock_normal : rowU base row22 = true := by kernel_rfl

theorem row23_checked : rowOK (store.vars base) table fuel base row23 = true := by kernel_rfl
theorem row23_claim_checked : rowCl (store.vars base) table fuel base row23 = true := by simp only [rowCl, row23_checked, Bool.or_true]
theorem row23_sock_normal : rowU base row23 = true := by kernel_rfl

theorem row24_checked : rowOK (store.vars base) table fuel base row24 = true := by kernel_rfl
theorem row24_claim_checked : rowCl (store.vars base) table fuel base row24 = true := by simp only [rowCl, row24_checked, Bool.or_true]
theorem row24_sock_normal : rowU base row24 = true := by kernel_rfl

theorem row25_checked : rowOK (store.vars base) table fuel base row25 = true := by kernel_rfl
theorem row25_claim_checked : rowCl (store.vars base) table fuel base row25 = true := by simp only [rowCl, row25_checked, Bool.or_true]
theorem row25_sock_normal : rowU base row25 = true := by kernel_rfl

theorem row26_checked : rowOK (store.vars base) table fuel base row26 = true := by kernel_rfl
theorem row26_claim_checked : rowCl (store.vars base) table fuel base row26 = true := by simp only [rowCl, row26_checked, Bool.or_true]
theorem row26_sock_normal : rowU base row26 = true := by kernel_rfl

theorem row27_checked : rowOK (store.vars base) table fuel base row27 = true := by kernel_rfl
theorem row27_claim_checked : rowCl (store.vars base) table fuel base row27 = true := by simp only [rowCl, row27_checked, Bool.or_true]
theorem row27_sock_normal : rowU base row27 = true := by kernel_rfl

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


end Gen.WalkKern
end Link
end Formalization
