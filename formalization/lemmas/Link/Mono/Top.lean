import lemmas.Link.Mono.Cut
import lemmas.Compiler.AnaRestPays

/-! # The top over both cuts (track MONO, run one, 2026-12-24)

**`fullTopH : NaryPartsAtL → MonoRunL → Fast.OptCoreOK → Ska.Full`**: a pure consequence of the top
`AnaR.fullTopF : MonoTrapL → NaryBodyL → Fast.OptCoreOK → Ska.Full` (`lemmas/Compiler/AnaRestPays.lean`), of the cut
of the trap of `+compile-unary` (`monoTrapL_of`, `Cut.lean`) and of DRV's cut of the n-ary body (`naryBodyL_of`,
`naryPartsL_of_at`, `lemmas/Link/Drv/GateEq.lean`).  The three hypotheses left:

* `NaryPartsAtL` (DRV's text): the open callee links T2 and T4 of `member`, at a root (T3, T5 and the gate of
  `+run-shape` are theorems: `ht3_drv`, `ht5_drv`, `Shape.hrs_drv`);
* `MonoRunL` (`Cut.lean`): the gate of `+run` at `mono` `&` at the door of the trap of `+compile-unary`;
* `Fast.OptCoreOK`: the optimizer's link.

Nothing is proved here beyond the composition. -/

namespace Formalization.Link

/-- **The top over both cuts.** -/
theorem fullTopH (hP : NaryPartsAtL) (hR : MonoRunL) (hC : Fast.OptCoreOK) : Ska.Full :=
  Formalization.Compiler.AnaR.fullTopF (monoTrapL_of hP hR) (naryBodyL_of (naryPartsL_of_at hP)) hC

end Formalization.Link

#print axioms Formalization.Link.fullTopH
