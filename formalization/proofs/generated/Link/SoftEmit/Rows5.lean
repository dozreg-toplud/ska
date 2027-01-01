import proofs.generated.Link.SoftEmit.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$/^8/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

open Nock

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


end Gen.SoftEmit
end Link
end Formalization
