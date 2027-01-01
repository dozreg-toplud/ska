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

theorem row96_claim_checked : rowCl (store.vars base) table fuel base row96 = true := by kernel_rfl
theorem row96_sock_normal : rowU base row96 = true := by kernel_rfl

theorem row97_claim_checked : rowCl (store.vars base) table fuel base row97 = true := by kernel_rfl
theorem row97_sock_normal : rowU base row97 = true := by kernel_rfl

theorem row98_claim_checked : rowCl (store.vars base) table fuel base row98 = true := by kernel_rfl
theorem row98_sock_normal : rowU base row98 = true := by kernel_rfl

theorem row99_claim_checked : rowCl (store.vars base) table fuel base row99 = true := by kernel_rfl
theorem row99_sock_normal : rowU base row99 = true := by kernel_rfl

theorem row100_claim_checked : rowCl (store.vars base) table fuel base row100 = true := by kernel_rfl
theorem row100_sock_normal : rowU base row100 = true := by kernel_rfl

theorem row101_claim_checked : rowCl (store.vars base) table fuel base row101 = true := by kernel_rfl
theorem row101_sock_normal : rowU base row101 = true := by kernel_rfl

theorem row102_claim_checked : rowCl (store.vars base) table fuel base row102 = true := by kernel_rfl
theorem row102_sock_normal : rowU base row102 = true := by kernel_rfl

theorem row103_claim_checked : rowCl (store.vars base) table fuel base row103 = true := by kernel_rfl
theorem row103_sock_normal : rowU base row103 = true := by kernel_rfl

theorem row104_claim_checked : rowCl (store.vars base) table fuel base row104 = true := by kernel_rfl
theorem row104_sock_normal : rowU base row104 = true := by kernel_rfl

theorem row105_claim_checked : rowCl (store.vars base) table fuel base row105 = true := by kernel_rfl
theorem row105_sock_normal : rowU base row105 = true := by kernel_rfl

theorem row106_claim_checked : rowCl (store.vars base) table fuel base row106 = true := by kernel_rfl
theorem row106_sock_normal : rowU base row106 = true := by kernel_rfl

theorem row107_claim_checked : rowCl (store.vars base) table fuel base row107 = true := by kernel_rfl
theorem row107_sock_normal : rowU base row107 = true := by kernel_rfl

theorem row108_claim_checked : rowCl (store.vars base) table fuel base row108 = true := by kernel_rfl
theorem row108_sock_normal : rowU base row108 = true := by kernel_rfl

theorem row109_claim_checked : rowCl (store.vars base) table fuel base row109 = true := by kernel_rfl
theorem row109_sock_normal : rowU base row109 = true := by kernel_rfl

theorem row110_claim_checked : rowCl (store.vars base) table fuel base row110 = true := by kernel_rfl
theorem row110_sock_normal : rowU base row110 = true := by kernel_rfl

theorem row111_claim_checked : rowCl (store.vars base) table fuel base row111 = true := by kernel_rfl
theorem row111_sock_normal : rowU base row111 = true := by kernel_rfl

theorem row112_claim_checked : rowCl (store.vars base) table fuel base row112 = true := by kernel_rfl
theorem row112_sock_normal : rowU base row112 = true := by kernel_rfl

theorem row113_claim_checked : rowCl (store.vars base) table fuel base row113 = true := by kernel_rfl
theorem row113_sock_normal : rowU base row113 = true := by kernel_rfl

theorem row114_claim_checked : rowCl (store.vars base) table fuel base row114 = true := by kernel_rfl
theorem row114_sock_normal : rowU base row114 = true := by kernel_rfl

theorem row115_claim_checked : rowCl (store.vars base) table fuel base row115 = true := by kernel_rfl
theorem row115_sock_normal : rowU base row115 = true := by kernel_rfl

theorem row116_claim_checked : rowCl (store.vars base) table fuel base row116 = true := by kernel_rfl
theorem row116_sock_normal : rowU base row116 = true := by kernel_rfl

theorem row117_claim_checked : rowCl (store.vars base) table fuel base row117 = true := by kernel_rfl
theorem row117_sock_normal : rowU base row117 = true := by kernel_rfl

theorem row118_claim_checked : rowCl (store.vars base) table fuel base row118 = true := by kernel_rfl
theorem row118_sock_normal : rowU base row118 = true := by kernel_rfl

theorem row119_claim_checked : rowCl (store.vars base) table fuel base row119 = true := by kernel_rfl
theorem row119_sock_normal : rowU base row119 = true := by kernel_rfl


end Gen.RunShape
end Link
end Formalization
