import proofs.generated.Link.RunShape.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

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


end Gen.RunShape
end Link
end Formalization
