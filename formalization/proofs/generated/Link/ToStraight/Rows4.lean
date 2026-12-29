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

theorem row40_claim_checked : rowCl (store.vars base) table fuel base row40 = true := by kernel_rfl
theorem row40_sock_normal : rowU base row40 = true := by kernel_rfl

theorem row41_claim_checked : rowCl (store.vars base) table fuel base row41 = true := by kernel_rfl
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

theorem row48_checked : rowOK (store.vars base) table fuel base row48 = true := by kernel_rfl
theorem row48_claim_checked : rowCl (store.vars base) table fuel base row48 = true := by simp only [rowCl, row48_checked, Bool.or_true]
theorem row48_sock_normal : rowU base row48 = true := by kernel_rfl

theorem row49_checked : rowOK (store.vars base) table fuel base row49 = true := by kernel_rfl
theorem row49_claim_checked : rowCl (store.vars base) table fuel base row49 = true := by simp only [rowCl, row49_checked, Bool.or_true]
theorem row49_sock_normal : rowU base row49 = true := by kernel_rfl


end Gen.ToStraight
end Link
end Formalization
