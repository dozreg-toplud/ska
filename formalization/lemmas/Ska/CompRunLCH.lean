import lemmas.Ska.CompHintArms
import lemmas.Run.Model.Ska.CompRunLCH

/-!
# `run` with hints: `runLCHG` and `runLCH` (generated)

Written by `tools/gen/runlch.py`; do not edit by hand.  README Gaps 24.

* `runLCHG env snd mono call`: the one run `runLCX` (`CompRunLC.lean`) at the
  hint law `some (snd, mono)`: `runLCG env call` with the cases of `+run` for
  hints (lines 4269 to 4360, described in `CompRunLC.lean`), which `runLCG`
  answers with `none`, with `snd` (`+sound`, read by `+past-if` and by the case
  `%mean`) and `mono`.
* `runLCH env snd mono`: `runLCHG` at the call law `callLM env mono`;
  `runLCHR` (`CompRingRunH.lean`) is the one at `callLMR env mono`.

Their cases unfold by `runLCX`'s equations (`simp only [runLCH, runLCHG, runLCX]`).
On nomms without hints `runLCH` is `runLCM` (`runLCH_eq`, `CompHintEq.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]



end Comp
end SkaModel
end Formalization
