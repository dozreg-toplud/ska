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

theorem row120_claim_checked : rowCl (store.vars base) table fuel base row120 = true := by kernel_rfl
theorem row120_sock_normal : rowU base row120 = true := by kernel_rfl

theorem row121_claim_checked : rowCl (store.vars base) table fuel base row121 = true := by kernel_rfl
theorem row121_sock_normal : rowU base row121 = true := by kernel_rfl

theorem row122_claim_checked : rowCl (store.vars base) table fuel base row122 = true := by kernel_rfl
theorem row122_sock_normal : rowU base row122 = true := by kernel_rfl

theorem row123_claim_checked : rowCl (store.vars base) table fuel base row123 = true := by kernel_rfl
theorem row123_sock_normal : rowU base row123 = true := by kernel_rfl

theorem row124_claim_checked : rowCl (store.vars base) table fuel base row124 = true := by kernel_rfl
theorem row124_sock_normal : rowU base row124 = true := by kernel_rfl

theorem row125_claim_checked : rowCl (store.vars base) table fuel base row125 = true := by kernel_rfl
theorem row125_sock_normal : rowU base row125 = true := by kernel_rfl

theorem row126_claim_checked : rowCl (store.vars base) table fuel base row126 = true := by kernel_rfl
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

theorem row133_checked : rowOK (store.vars base) table fuel base row133 = true := by kernel_rfl
theorem row133_claim_checked : rowCl (store.vars base) table fuel base row133 = true := by simp only [rowCl, row133_checked, Bool.or_true]
theorem row133_sock_normal : rowU base row133 = true := by kernel_rfl

theorem row134_claim_checked : rowCl (store.vars base) table fuel base row134 = true := by kernel_rfl
theorem row134_sock_normal : rowU base row134 = true := by kernel_rfl

theorem row135_claim_checked : rowCl (store.vars base) table fuel base row135 = true := by kernel_rfl
theorem row135_sock_normal : rowU base row135 = true := by kernel_rfl

theorem row136_claim_checked : rowCl (store.vars base) table fuel base row136 = true := by kernel_rfl
theorem row136_sock_normal : rowU base row136 = true := by kernel_rfl

theorem row137_checked : rowOK (store.vars base) table fuel base row137 = true := by kernel_rfl
theorem row137_claim_checked : rowCl (store.vars base) table fuel base row137 = true := by simp only [rowCl, row137_checked, Bool.or_true]
theorem row137_sock_normal : rowU base row137 = true := by kernel_rfl

theorem row138_checked : rowOK (store.vars base) table fuel base row138 = true := by kernel_rfl
theorem row138_claim_checked : rowCl (store.vars base) table fuel base row138 = true := by simp only [rowCl, row138_checked, Bool.or_true]
theorem row138_sock_normal : rowU base row138 = true := by kernel_rfl

theorem row139_claim_checked : rowCl (store.vars base) table fuel base row139 = true := by kernel_rfl
theorem row139_sock_normal : rowU base row139 = true := by kernel_rfl

theorem row140_claim_checked : rowCl (store.vars base) table fuel base row140 = true := by kernel_rfl
theorem row140_sock_normal : rowU base row140 = true := by kernel_rfl

theorem row141_claim_checked : rowCl (store.vars base) table fuel base row141 = true := by kernel_rfl
theorem row141_sock_normal : rowU base row141 = true := by kernel_rfl

theorem row142_claim_checked : rowCl (store.vars base) table fuel base row142 = true := by kernel_rfl
theorem row142_sock_normal : rowU base row142 = true := by kernel_rfl

theorem row143_claim_checked : rowCl (store.vars base) table fuel base row143 = true := by kernel_rfl
theorem row143_sock_normal : rowU base row143 = true := by kernel_rfl


end Gen.RunShape
end Link
end Formalization
