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

theorem row54_checked : rowOK (store.vars base) table fuel base row54 = true := by kernel_rfl
theorem row54_claim_checked : rowCl (store.vars base) table fuel base row54 = true := by simp only [rowCl, row54_checked, Bool.or_true]
theorem row54_sock_normal : rowU base row54 = true := by kernel_rfl

theorem row55_checked : rowOK (store.vars base) table fuel base row55 = true := by kernel_rfl
theorem row55_claim_checked : rowCl (store.vars base) table fuel base row55 = true := by simp only [rowCl, row55_checked, Bool.or_true]
theorem row55_sock_normal : rowU base row55 = true := by kernel_rfl

theorem row56_checked : rowOK (store.vars base) table fuel base row56 = true := by kernel_rfl
theorem row56_claim_checked : rowCl (store.vars base) table fuel base row56 = true := by simp only [rowCl, row56_checked, Bool.or_true]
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

theorem row62_checked : rowOK (store.vars base) table fuel base row62 = true := by kernel_rfl
theorem row62_claim_checked : rowCl (store.vars base) table fuel base row62 = true := by simp only [rowCl, row62_checked, Bool.or_true]
theorem row62_sock_normal : rowU base row62 = true := by kernel_rfl

theorem row63_checked : rowOK (store.vars base) table fuel base row63 = true := by kernel_rfl
theorem row63_claim_checked : rowCl (store.vars base) table fuel base row63 = true := by simp only [rowCl, row63_checked, Bool.or_true]
theorem row63_sock_normal : rowU base row63 = true := by kernel_rfl

theorem row64_checked : rowOK (store.vars base) table fuel base row64 = true := by kernel_rfl
theorem row64_claim_checked : rowCl (store.vars base) table fuel base row64 = true := by simp only [rowCl, row64_checked, Bool.or_true]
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

theorem row68_checked : rowOK (store.vars base) table fuel base row68 = true := by kernel_rfl
theorem row68_claim_checked : rowCl (store.vars base) table fuel base row68 = true := by simp only [rowCl, row68_checked, Bool.or_true]
theorem row68_sock_normal : rowU base row68 = true := by kernel_rfl

theorem row69_checked : rowOK (store.vars base) table fuel base row69 = true := by kernel_rfl
theorem row69_claim_checked : rowCl (store.vars base) table fuel base row69 = true := by simp only [rowCl, row69_checked, Bool.or_true]
theorem row69_sock_normal : rowU base row69 = true := by kernel_rfl

theorem row70_checked : rowOK (store.vars base) table fuel base row70 = true := by kernel_rfl
theorem row70_claim_checked : rowCl (store.vars base) table fuel base row70 = true := by simp only [rowCl, row70_checked, Bool.or_true]
theorem row70_sock_normal : rowU base row70 = true := by kernel_rfl

theorem row71_checked : rowOK (store.vars base) table fuel base row71 = true := by kernel_rfl
theorem row71_claim_checked : rowCl (store.vars base) table fuel base row71 = true := by simp only [rowCl, row71_checked, Bool.or_true]
theorem row71_sock_normal : rowU base row71 = true := by kernel_rfl


end Gen.RunShape
end Link
end Formalization
