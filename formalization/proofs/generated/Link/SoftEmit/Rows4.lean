import proofs.generated.Link.SoftEmit.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

open Nock

theorem row40_claim_checked : rowCl (store.vars base) table fuel base row40 = true := by kernel_rfl
theorem row40_sock_normal : rowU base row40 = true := by kernel_rfl

theorem row41_claim_checked : rowCl (store.vars base) table fuel base row41 = true := by kernel_rfl
theorem row41_sock_normal : rowU base row41 = true := by kernel_rfl

theorem row42_claim_checked : rowCl (store.vars base) table fuel base row42 = true := by kernel_rfl
theorem row42_sock_normal : rowU base row42 = true := by kernel_rfl

theorem row43_claim_checked : rowCl (store.vars base) table fuel base row43 = true := by kernel_rfl
theorem row43_sock_normal : rowU base row43 = true := by kernel_rfl

theorem row44_claim_checked : rowCl (store.vars base) table fuel base row44 = true := by kernel_rfl
theorem row44_sock_normal : rowU base row44 = true := by kernel_rfl

theorem row45_claim_checked : rowCl (store.vars base) table fuel base row45 = true := by kernel_rfl
theorem row45_sock_normal : rowU base row45 = true := by kernel_rfl

theorem row46_claim_checked : rowCl (store.vars base) table fuel base row46 = true := by kernel_rfl
theorem row46_sock_normal : rowU base row46 = true := by kernel_rfl

theorem row47_claim_checked : rowCl (store.vars base) table fuel base row47 = true := by kernel_rfl
theorem row47_sock_normal : rowU base row47 = true := by kernel_rfl

theorem row48_claim_checked : rowCl (store.vars base) table fuel base row48 = true := by kernel_rfl
theorem row48_sock_normal : rowU base row48 = true := by kernel_rfl

theorem row49_claim_checked : rowCl (store.vars base) table fuel base row49 = true := by kernel_rfl
theorem row49_sock_normal : rowU base row49 = true := by kernel_rfl


end Gen.SoftEmit
end Link
end Formalization
