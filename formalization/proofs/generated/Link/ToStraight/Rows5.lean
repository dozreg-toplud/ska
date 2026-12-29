import proofs.generated.Link.ToStraight.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$+ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$+ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$+ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$+ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$+ s7/map-regs/$/$+ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$+ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$+ s6/comp/$/to-straight/$/^3/$/^0/$+ s6/comp/$/to-straight/$/^3/$/^gate/$+ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$+ s7/blob/$+ s15/map/$/^0/$+ s6/comp/$/to-straight/$/^3/$+ s6/comp/$/to-straight/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ToStraight

open Nock

theorem row50_checked : rowOK (store.vars base) table fuel base row50 = true := by kernel_rfl
theorem row50_claim_checked : rowCl (store.vars base) table fuel base row50 = true := by simp only [rowCl, row50_checked, Bool.or_true]
theorem row50_sock_normal : rowU base row50 = true := by kernel_rfl

theorem row51_claim_checked : rowCl (store.vars base) table fuel base row51 = true := by kernel_rfl
theorem row51_sock_normal : rowU base row51 = true := by kernel_rfl

theorem row52_checked : rowOK (store.vars base) table fuel base row52 = true := by kernel_rfl
theorem row52_claim_checked : rowCl (store.vars base) table fuel base row52 = true := by simp only [rowCl, row52_checked, Bool.or_true]
theorem row52_sock_normal : rowU base row52 = true := by kernel_rfl

theorem row53_claim_checked : rowCl (store.vars base) table fuel base row53 = true := by kernel_rfl
theorem row53_sock_normal : rowU base row53 = true := by kernel_rfl

theorem row54_claim_checked : rowCl (store.vars base) table fuel base row54 = true := by kernel_rfl
theorem row54_sock_normal : rowU base row54 = true := by kernel_rfl

theorem row55_claim_checked : rowCl (store.vars base) table fuel base row55 = true := by kernel_rfl
theorem row55_sock_normal : rowU base row55 = true := by kernel_rfl

theorem row56_claim_checked : rowCl (store.vars base) table fuel base row56 = true := by kernel_rfl
theorem row56_sock_normal : rowU base row56 = true := by kernel_rfl

theorem row57_claim_checked : rowCl (store.vars base) table fuel base row57 = true := by kernel_rfl
theorem row57_sock_normal : rowU base row57 = true := by kernel_rfl

theorem row58_claim_checked : rowCl (store.vars base) table fuel base row58 = true := by kernel_rfl
theorem row58_sock_normal : rowU base row58 = true := by kernel_rfl

theorem row59_claim_checked : rowCl (store.vars base) table fuel base row59 = true := by kernel_rfl
theorem row59_sock_normal : rowU base row59 = true := by kernel_rfl


end Gen.ToStraight
end Link
end Formalization
