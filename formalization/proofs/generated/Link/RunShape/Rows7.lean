import proofs.generated.Link.RunShape.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

theorem row161_claim_checked : rowCl (store.vars base) table fuel base row161 = true := by kernel_rfl
theorem row161_sock_normal : rowU base row161 = true := by kernel_rfl

theorem row162_claim_checked : rowCl (store.vars base) table fuel base row162 = true := by kernel_rfl
theorem row162_sock_normal : rowU base row162 = true := by kernel_rfl

theorem row163_claim_checked : rowCl (store.vars base) table fuel base row163 = true := by kernel_rfl
theorem row163_sock_normal : rowU base row163 = true := by kernel_rfl

theorem row164_claim_checked : rowCl (store.vars base) table fuel base row164 = true := by kernel_rfl
theorem row164_sock_normal : rowU base row164 = true := by kernel_rfl

theorem row165_claim_checked : rowCl (store.vars base) table fuel base row165 = true := by kernel_rfl
theorem row165_sock_normal : rowU base row165 = true := by kernel_rfl

theorem row166_claim_checked : rowCl (store.vars base) table fuel base row166 = true := by kernel_rfl
theorem row166_sock_normal : rowU base row166 = true := by kernel_rfl

theorem row167_claim_checked : rowCl (store.vars base) table fuel base row167 = true := by kernel_rfl
theorem row167_sock_normal : rowU base row167 = true := by kernel_rfl

theorem row168_claim_checked : rowCl (store.vars base) table fuel base row168 = true := by kernel_rfl
theorem row168_sock_normal : rowU base row168 = true := by kernel_rfl

theorem row169_claim_checked : rowCl (store.vars base) table fuel base row169 = true := by kernel_rfl
theorem row169_sock_normal : rowU base row169 = true := by kernel_rfl

theorem row170_claim_checked : rowCl (store.vars base) table fuel base row170 = true := by kernel_rfl
theorem row170_sock_normal : rowU base row170 = true := by kernel_rfl

theorem row171_claim_checked : rowCl (store.vars base) table fuel base row171 = true := by kernel_rfl
theorem row171_sock_normal : rowU base row171 = true := by kernel_rfl

theorem row172_claim_checked : rowCl (store.vars base) table fuel base row172 = true := by kernel_rfl
theorem row172_sock_normal : rowU base row172 = true := by kernel_rfl

theorem row173_claim_checked : rowCl (store.vars base) table fuel base row173 = true := by kernel_rfl
theorem row173_sock_normal : rowU base row173 = true := by kernel_rfl

theorem row174_claim_checked : rowCl (store.vars base) table fuel base row174 = true := by kernel_rfl
theorem row174_sock_normal : rowU base row174 = true := by kernel_rfl

theorem row175_claim_checked : rowCl (store.vars base) table fuel base row175 = true := by kernel_rfl
theorem row175_sock_normal : rowU base row175 = true := by kernel_rfl

theorem row176_claim_checked : rowCl (store.vars base) table fuel base row176 = true := by kernel_rfl
theorem row176_sock_normal : rowU base row176 = true := by kernel_rfl

theorem row177_claim_checked : rowCl (store.vars base) table fuel base row177 = true := by kernel_rfl
theorem row177_sock_normal : rowU base row177 = true := by kernel_rfl

theorem row178_claim_checked : rowCl (store.vars base) table fuel base row178 = true := by kernel_rfl
theorem row178_sock_normal : rowU base row178 = true := by kernel_rfl

theorem row179_claim_checked : rowCl (store.vars base) table fuel base row179 = true := by kernel_rfl
theorem row179_sock_normal : rowU base row179 = true := by kernel_rfl

theorem row180_claim_checked : rowCl (store.vars base) table fuel base row180 = true := by kernel_rfl
theorem row180_sock_normal : rowU base row180 = true := by kernel_rfl

theorem row181_claim_checked : rowCl (store.vars base) table fuel base row181 = true := by kernel_rfl
theorem row181_sock_normal : rowU base row181 = true := by kernel_rfl

theorem row182_claim_checked : rowCl (store.vars base) table fuel base row182 = true := by kernel_rfl
theorem row182_sock_normal : rowU base row182 = true := by kernel_rfl

theorem row183_claim_checked : rowCl (store.vars base) table fuel base row183 = true := by kernel_rfl
theorem row183_sock_normal : rowU base row183 = true := by kernel_rfl


end Gen.RunShape
end Link
end Formalization
