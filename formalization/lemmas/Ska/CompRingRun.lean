import lemmas.Ska.CompRunLCM
import lemmas.Ska.CompRunLCG
import lemmas.Ska.CompRingCall

/-!
# `run` with the flag `mono` and calls through rings: `runLCMR`

* `runLCMR env mono sup`: the run over a call law `runLCG` (`CompRunLCG.lean`) at the law
  `callLMR env mono` (`CompRingCall.lean`): `runLCM env mono sup` with the case `%2` as `callLMR`,
  where a direct call to a callee with a ring emits `%caf` / `%csf` / `%jmf` / `%jsf` where
  `callLM` fails.  Its cases unfold by `runLCG`'s equations (`simp only [runLCMR, runLCG]`).

Where no direct callee has a ring it is `runLCM` (`runLCMR_eq`, `CompRingRunEq.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

abbrev runLCMR [HoonMapKeys Map] (env : CallEnv) (mono : Bool) :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCG env (callLMR env mono)

end Comp
end SkaModel
end Formalization
