import lemmas.Ska.CompCall
import lemmas.Run.Model.Ska.CompRunLC

/-!
# `run` with calls and hints: `runLCX`, `runLCG` and `runLC` (generated)

Written by `tools/gen/runlc.py` from the text of `runL`, `sixNextFork`,
`sixNextSimple` and `sixNextL` of `CompLazyRun.lean` and the hint cases of
`+run`; do not edit by hand.

* `pastIfL snd nex nom region`: `+past-if` (line 5153).  The sure need of
  the product goes to a block of its own past the hint's epilogue, unless its
  lock is small and `+sound` of `nom` holds of its ordered form; `snd` is
  `+sound` (`+sound-far` with the code table and depth `3`), a parameter of
  the hinted run (`SofModel.lean` has its model, `soundFar`).
* `meanKonst env b k`: `+mean-konst` (line 4627), the constant pushed for a
  deferred `%mean` instead of its arm: `k` when the arm's code entry is pure.
* `sixNextForkC`, `sixNextSimpleC`, `sixNextLC`: the arms of `%6` for a goal
  `%next` with the code table `cod` that `+hinted` reads (the originals
  pass `noCode`, which answers no callee).
* `runLCX env call hint sup`: `runL` with the case `%2` as `call` applied to
  the runs of `p` and `q` (the call law), the code table `env.cod` for
  `+past` and `+past-fork`, the parameter `sup` of `+run` (`some p` when `q`
  of `[7 p q]` is compiled, inherited everywhere else: the Hoon's
  `$(nomm q.nomm, sup `p.nomm)` and `$(nomm ..., goal ...)`, which keeps the
  sample's `sup`), and the hint law `hint`: at `some (snd, mono)` the cases
  of `+run` for hints (lines 4269 to 4360) with `+sound` `snd` and the flag
  `mono`, at `none` the answer `none` there.  The hint cases:
  * `n11s`: a tag that is not `hint-static` is `q` alone; a static one gets
    `+simple-next`, `+past-if`, the epilogue `%hse`, `q`, `+lazy-bound`, the
    prologue `%hsp`;
  * `n11d`: a tag that is not `hint-dynamic` is `q`, then (unless
    `+safe-nomm` of the clue) `+past` and the clue run with no need, `+copy`;
    a dynamic one is the static case with a register `toke`, `%hde`, `%hdp`,
    and the clue run last into `toke`;
  * `mean`: with `mono` and no constant (`+mean-konst`) the dynamic case for
    `%mean`; with a constant the same with `%hce`/`%hcp` and the trap run
    with no need; with `mono` `|` and no constant `none` (not modelled here:
    the deferred `%mean` with the soft calls of `+soft-new`/`+soft-bond`,
    which `runLCS2` has);
  * `n12`: `+simple-next`, `+kerf`, the block of `%spy`, the path then the
    reference.
* `runLCG env call`: `runLCX env call none`.  `runLC env`: `runLCG` at
  `callL env` (README Gaps 12.9).  `runLCM` (`CompRunLCM.lean`) and `runLCMR`
  (`CompRingRun.lean`) are the abbrevs at `callLM env mono` and
  `callLMR env mono`; `runLCHG env snd mono call` (`CompRunLCH.lean`) is
  `runLCX env call (some (snd, mono))`.  A site that unfolds one of them by
  name also names `runLCG` or `runLCHG`, and `runLCX`
  (`simp only [runLC, runLCG, runLCX]`).

On nomms without `%2` and hints `runLC` is `runL` (`runLC_eq`, `CompRunLCEq.lean`).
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
