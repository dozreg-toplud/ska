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

theorem row72_checked : rowOK (store.vars base) table fuel base row72 = true := by kernel_rfl
theorem row72_claim_checked : rowCl (store.vars base) table fuel base row72 = true := by simp only [rowCl, row72_checked, Bool.or_true]
theorem row72_sock_normal : rowU base row72 = true := by kernel_rfl

theorem row73_checked : rowOK (store.vars base) table fuel base row73 = true := by kernel_rfl
theorem row73_claim_checked : rowCl (store.vars base) table fuel base row73 = true := by simp only [rowCl, row73_checked, Bool.or_true]
theorem row73_sock_normal : rowU base row73 = true := by kernel_rfl

theorem row74_claim_checked : rowCl (store.vars base) table fuel base row74 = true := by kernel_rfl
theorem row74_sock_normal : rowU base row74 = true := by kernel_rfl

theorem row75_checked : rowOK (store.vars base) table fuel base row75 = true := by kernel_rfl
theorem row75_claim_checked : rowCl (store.vars base) table fuel base row75 = true := by simp only [rowCl, row75_checked, Bool.or_true]
theorem row75_sock_normal : rowU base row75 = true := by kernel_rfl

theorem row76_checked : rowOK (store.vars base) table fuel base row76 = true := by kernel_rfl
theorem row76_claim_checked : rowCl (store.vars base) table fuel base row76 = true := by simp only [rowCl, row76_checked, Bool.or_true]
theorem row76_sock_normal : rowU base row76 = true := by kernel_rfl

theorem row77_checked : rowOK (store.vars base) table fuel base row77 = true := by kernel_rfl
theorem row77_claim_checked : rowCl (store.vars base) table fuel base row77 = true := by simp only [rowCl, row77_checked, Bool.or_true]
theorem row77_sock_normal : rowU base row77 = true := by kernel_rfl

theorem row78_checked : rowOK (store.vars base) table fuel base row78 = true := by kernel_rfl
theorem row78_claim_checked : rowCl (store.vars base) table fuel base row78 = true := by simp only [rowCl, row78_checked, Bool.or_true]
theorem row78_sock_normal : rowU base row78 = true := by kernel_rfl

theorem row79_checked : rowOK (store.vars base) table fuel base row79 = true := by kernel_rfl
theorem row79_claim_checked : rowCl (store.vars base) table fuel base row79 = true := by simp only [rowCl, row79_checked, Bool.or_true]
theorem row79_sock_normal : rowU base row79 = true := by kernel_rfl

theorem row80_checked : rowOK (store.vars base) table fuel base row80 = true := by kernel_rfl
theorem row80_claim_checked : rowCl (store.vars base) table fuel base row80 = true := by simp only [rowCl, row80_checked, Bool.or_true]
theorem row80_sock_normal : rowU base row80 = true := by kernel_rfl

theorem row81_checked : rowOK (store.vars base) table fuel base row81 = true := by kernel_rfl
theorem row81_claim_checked : rowCl (store.vars base) table fuel base row81 = true := by simp only [rowCl, row81_checked, Bool.or_true]
theorem row81_sock_normal : rowU base row81 = true := by kernel_rfl

theorem row82_checked : rowOK (store.vars base) table fuel base row82 = true := by kernel_rfl
theorem row82_claim_checked : rowCl (store.vars base) table fuel base row82 = true := by simp only [rowCl, row82_checked, Bool.or_true]
theorem row82_sock_normal : rowU base row82 = true := by kernel_rfl

theorem row83_checked : rowOK (store.vars base) table fuel base row83 = true := by kernel_rfl
theorem row83_claim_checked : rowCl (store.vars base) table fuel base row83 = true := by simp only [rowCl, row83_checked, Bool.or_true]
theorem row83_sock_normal : rowU base row83 = true := by kernel_rfl

theorem row84_checked : rowOK (store.vars base) table fuel base row84 = true := by kernel_rfl
theorem row84_claim_checked : rowCl (store.vars base) table fuel base row84 = true := by simp only [rowCl, row84_checked, Bool.or_true]
theorem row84_sock_normal : rowU base row84 = true := by kernel_rfl

theorem row85_checked : rowOK (store.vars base) table fuel base row85 = true := by kernel_rfl
theorem row85_claim_checked : rowCl (store.vars base) table fuel base row85 = true := by simp only [rowCl, row85_checked, Bool.or_true]
theorem row85_sock_normal : rowU base row85 = true := by kernel_rfl

theorem row86_checked : rowOK (store.vars base) table fuel base row86 = true := by kernel_rfl
theorem row86_claim_checked : rowCl (store.vars base) table fuel base row86 = true := by simp only [rowCl, row86_checked, Bool.or_true]
theorem row86_sock_normal : rowU base row86 = true := by kernel_rfl

theorem row87_checked : rowOK (store.vars base) table fuel base row87 = true := by kernel_rfl
theorem row87_claim_checked : rowCl (store.vars base) table fuel base row87 = true := by simp only [rowCl, row87_checked, Bool.or_true]
theorem row87_sock_normal : rowU base row87 = true := by kernel_rfl

theorem row88_checked : rowOK (store.vars base) table fuel base row88 = true := by kernel_rfl
theorem row88_claim_checked : rowCl (store.vars base) table fuel base row88 = true := by simp only [rowCl, row88_checked, Bool.or_true]
theorem row88_sock_normal : rowU base row88 = true := by kernel_rfl

theorem row89_checked : rowOK (store.vars base) table fuel base row89 = true := by kernel_rfl
theorem row89_claim_checked : rowCl (store.vars base) table fuel base row89 = true := by simp only [rowCl, row89_checked, Bool.or_true]
theorem row89_sock_normal : rowU base row89 = true := by kernel_rfl

theorem row90_claim_checked : rowCl (store.vars base) table fuel base row90 = true := by kernel_rfl
theorem row90_sock_normal : rowU base row90 = true := by kernel_rfl

theorem row91_claim_checked : rowCl (store.vars base) table fuel base row91 = true := by kernel_rfl
theorem row91_sock_normal : rowU base row91 = true := by kernel_rfl

theorem row92_claim_checked : rowCl (store.vars base) table fuel base row92 = true := by kernel_rfl
theorem row92_sock_normal : rowU base row92 = true := by kernel_rfl

theorem row93_claim_checked : rowCl (store.vars base) table fuel base row93 = true := by kernel_rfl
theorem row93_sock_normal : rowU base row93 = true := by kernel_rfl

theorem row94_claim_checked : rowCl (store.vars base) table fuel base row94 = true := by kernel_rfl
theorem row94_sock_normal : rowU base row94 = true := by kernel_rfl

theorem row95_claim_checked : rowCl (store.vars base) table fuel base row95 = true := by kernel_rfl
theorem row95_sock_normal : rowU base row95 = true := by kernel_rfl


end Gen.RunShape
end Link
end Formalization
