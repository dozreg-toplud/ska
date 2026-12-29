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


end Gen.ToStraight
end Link
end Formalization
