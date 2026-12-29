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

theorem row60_claim_checked : rowCl (store.vars base) table fuel base row60 = true := by kernel_rfl
theorem row60_sock_normal : rowU base row60 = true := by kernel_rfl

theorem row61_claim_checked : rowCl (store.vars base) table fuel base row61 = true := by kernel_rfl
theorem row61_sock_normal : rowU base row61 = true := by kernel_rfl

theorem row62_claim_checked : rowCl (store.vars base) table fuel base row62 = true := by kernel_rfl
theorem row62_sock_normal : rowU base row62 = true := by kernel_rfl

theorem row63_claim_checked : rowCl (store.vars base) table fuel base row63 = true := by kernel_rfl
theorem row63_sock_normal : rowU base row63 = true := by kernel_rfl

theorem row64_claim_checked : rowCl (store.vars base) table fuel base row64 = true := by kernel_rfl
theorem row64_sock_normal : rowU base row64 = true := by kernel_rfl

theorem row65_claim_checked : rowCl (store.vars base) table fuel base row65 = true := by kernel_rfl
theorem row65_sock_normal : rowU base row65 = true := by kernel_rfl

theorem row66_claim_checked : rowCl (store.vars base) table fuel base row66 = true := by kernel_rfl
theorem row66_sock_normal : rowU base row66 = true := by kernel_rfl

theorem row67_claim_checked : rowCl (store.vars base) table fuel base row67 = true := by kernel_rfl
theorem row67_sock_normal : rowU base row67 = true := by kernel_rfl

theorem row68_claim_checked : rowCl (store.vars base) table fuel base row68 = true := by kernel_rfl
theorem row68_sock_normal : rowU base row68 = true := by kernel_rfl

theorem row69_claim_checked : rowCl (store.vars base) table fuel base row69 = true := by kernel_rfl
theorem row69_sock_normal : rowU base row69 = true := by kernel_rfl


end Gen.ToStraight
end Link
end Formalization
