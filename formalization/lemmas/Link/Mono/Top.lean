import lemmas.Link.Mono.Cut
import lemmas.Compiler.AnaRestPays
import lemmas.Link.Gate.OptNock

/-! # The top over both cuts (track MONO, run one, 2026-12-24)

**`fullTopH : NaryPartsAtL → MonoRunL → Fast.OptCoreOK → Ska.Full`**: a pure consequence of the top
`AnaR.fullTopF : MonoTrapL → NaryBodyL → Fast.OptCoreOK → Ska.Full` (`lemmas/Compiler/AnaRestPays.lean`), of the cut
of the trap of `+compile-unary` (`monoTrapL_of`, `Cut.lean`) and of DRV's cut of the n-ary body (`naryBodyL_of`,
`naryPartsL_of_at`, `lemmas/Link/Drv/GateEq.lean`).  Its three hypotheses:

* `NaryPartsAtL` (DRV's text): the open callee link T2 of `member`, at a root (T3, T4, T5 and the gate of
  `+run-shape` are theorems: `ht3_drv`, `ht4_drv`, `ht5_drv`, `Shape.hrs_drv`);
* `MonoRunL` (`Cut.lean`): the gate of `+run` at `mono` `&` at the door of the trap of `+compile-unary`;
* `Fast.OptCoreOK`: the optimizer's link, a theorem (`Gate.optCoreOK_of`, `lemmas/Link/Gate/OptNock.lean`).

**`fullTopI : NaryPartsAtL → MonoRunL → Ska.Full`**: `fullTopH` with the optimizer's link paid; the two hypotheses
left are the first two above.

Nothing is proved here beyond the composition. -/

namespace Formalization.Link

/-- **The top over both cuts.** -/
theorem fullTopH (hP : NaryPartsAtL) (hR : MonoRunL) (hC : Fast.OptCoreOK) : Ska.Full :=
  Formalization.Compiler.AnaR.fullTopF (monoTrapL_of hP hR) (naryBodyL_of (naryPartsL_of_at hP)) hC

/-- **The top with the optimizer's link paid** (`Gate.optCoreOK_of`). -/
theorem fullTopI (hP : NaryPartsAtL) (hR : MonoRunL) : Ska.Full :=
  fullTopH hP hR Gate.optCoreOK_of

end Formalization.Link

#print axioms Formalization.Link.fullTopH
#print axioms Formalization.Link.fullTopI
