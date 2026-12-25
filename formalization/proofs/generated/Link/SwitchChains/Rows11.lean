import proofs.generated.Link.SwitchChains.Tree

/-
The checks of some rows of this table: the kernel runs the checker on one row at a time (`rowN_checked`: the
certificate of row N passes; `rowN_sock_normal`, `rowN_claim_checked`: the two facts that `Checked.lean` collects for the whole table).
Arms: s5/bb-topo/$/^0/$/^0/$ s5/bb-topo/$/^0/$ s5/bb-topo/$ s5/rev-cfg/$/^0/$/^0/$ s5/rev-cfg/$/^0/$ s5/rev-cfg/$ s7/jmp-regs/$+ s7/get-regs/$ s7/pole/$+ s5/switch-chains/$/^0/$ s5/switch-chains/$/^1/$/^0/$ s5/switch-chains/$/^1/$ s5/switch-chains/$/^8/$ s5/switch-chains/$/^6/$/^0/$/^0/$ s5/switch-chains/$/^4/$/^0/$ s5/switch-chains/$/^2/$ s5/switch-chains/$/^4/$ s5/switch-chains/$/^3/$ s5/switch-chains/$/^5/$ s5/switch-chains/$/^6/$/^0/$ s5/switch-chains/$/^6/$ s5/switch-chains/$/^7/$ s5/switch-chains/$/^9/$/^2/$ s5/switch-chains/$/^9/$/^5/$ s5/switch-chains/$/^9/$/^7/$ s5/switch-chains/$/^9/$ s5/switch-chains/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SwitchChains

open Nock

theorem row11_checked : rowOK (store.vars base) table fuel base row11 = true := by kernel_rfl
theorem row11_claim_checked : rowCl (store.vars base) table fuel base row11 = true := by simp only [rowCl, row11_checked, Bool.or_true]
theorem row11_sock_normal : rowU base row11 = true := by kernel_rfl


end Gen.SwitchChains
end Link
end Formalization
