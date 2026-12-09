import lemmas.Compiler.CompRunSt
import lemmas.Compiler.CompRunStRes
import lemmas.Compiler.CompRunTNCons
import lemmas.Compiler.CompRunTNTen

/-! # The results of the cons case and `%10` of `+run` on any run state `M : RunSt` (tracks K23, K24)

Neither case reads `soft.gen`: each threads the rest to the runs of its parts.  So each is stated
ONCE on `M : RunSt` (`CompRunSt.lean`), for sub-runs that may change the state (at `MS`: the soft
map), against the model text with every `CM` step under `M.lift`.

* `ResM`: what a part returns (`PartM`, a part as a run function, is in `CompRunStTen.lean`);
* `res_consTailM`, `res_consNextM`, **`res_consM`**: the result `GRes` (the proof of `res_consRNG`);
* **`res_tenM`**: the result of `%10` at an axis not `0`; its model tail IS `consTailM` (with `q`,
  `v` for `p`, `q` and `+into`'s `rec`, `don` for `hed`, `tel`), so the result of the tail is proved
  once.

The links of both cases (`consTailM`, `linkM_consTail`, `consNextM`, `linkM_consNext`, `consPickM`,
`linkM_consPick`, `consM`, `consM_done`, `linkM_cons`, `tenM`, `linkM_tenTail`, `linkM_ten`) are in
`CompRunStTen.lean` since track M15, under the first copies of the cases, so that every copy is an
instance.

Instances: `runLCS2` at `MS` (`runLCS2_cons`, `runLCS2_n10`, the class `comp_run_softChain2`),
`runLCM` at `mono` `|` at the run state `MQ Q` (`CompRunSoftQ.lean`). 
**Track M19 (2026-12-09)**: the results moved, unchanged, to `CompRunStRes.lean` (above the copies of
the towers); this file imports it.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

end Compiler
end Formalization
