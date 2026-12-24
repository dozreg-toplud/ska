import lemmas.Link.Heavy.RunParts
import lemmas.Link.Heavy.MonoRun
import lemmas.Link.Mono.Top

/-! # `Ska.Full`, with no hypothesis (tracks PIL and RUM, 2026-12-24)

**`ska_full : Ska.Full`** (`core/Statement.lean`): the top `fullTopI : NaryPartsAtL → MonoRunL → Ska.Full`
(`lemmas/Link/Mono/Top.lean`) at its two hypotheses as theorems of the committed table `RunTrap`:

* `naryPartsAtL_rt : NaryPartsAtL` (`lemmas/Link/Heavy/RunParts.lean`, track PIL): from the gate of `+run` at `mono` `|`;
* `monoRunL : MonoRunL` (`lemmas/Link/Heavy/MonoRun.lean`, track RUM): from the gate of `+run` at `mono` `&`.

Both are closed propositions, so nothing is unified here.  One application; nothing else is proved in this file.  It
stands in `lemmas/Link/Heavy/`: the table `RunTrap` is audited by the heavy audit (`K/tools/ma-heavy.sh`) and not by
the local one.  (The same through the two gates: `fullTop_at_gates runGate_rt runGateM run_door_at run_door_at`,
`lemmas/Link/Mono/TopOfGates.lean`; track PIL's draft.) -/

namespace Formalization.Link

/-- **`Ska.Full`, with no hypothesis.** -/
theorem ska_full : Ska.Full := fullTopI naryPartsAtL_rt monoRunL

end Formalization.Link

#print axioms Formalization.Link.ska_full
