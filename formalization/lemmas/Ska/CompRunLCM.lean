import lemmas.Ska.CompRunLCG
import lemmas.Ska.CompDirectM

/-!
# `run` with the flag `mono`: `runLCM`

* `runLCM env mono sup`: the run over a call law `runLCG` (`CompRunLCG.lean`) at the law
  `callLM env mono` (`CompDirectM.lean`): `runLC env sup` with the flag `mono` of `+run` (the
  Hoon's `$(...)` keeps it) and the case `%2` as `callLM env mono`: with `mono` `&` a direct call
  goes through `+mono-try-call` (`callDM`), otherwise it is `callL`.  Its cases unfold by
  `runLCG`'s equations (`simp only [runLCM, runLCG]`).

With `mono := false` it is `runLC`, and with `mono := true` on nomms without a direct call too
(`runLCM_eq`, `CompDirectMEq.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

abbrev runLCM [HoonMapKeys Map] (env : CallEnv) (mono : Bool) :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCG env (callLM env mono)

end Comp
end SkaModel
end Formalization
