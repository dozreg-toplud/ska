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


end Gen.SoftEmit
end Link
end Formalization
