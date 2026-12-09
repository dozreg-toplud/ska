import lemmas.Ska.CompRunLCH
import lemmas.Ska.CompRingCall

/-!
# `run` with hints and calls through rings: `runLCHR`

* `runLCHR env snd mono sup`: the hinted run over a call law `runLCHG` (`CompRunLCH.lean`) at the
  law `callLMR env mono` (`CompRingCall.lean`): `runLCH env snd mono sup` with the case `%2` as
  `callLMR`, where a direct call to a callee with a ring, also under a hint, emits `%caf` / `%csf` /
  `%jmf` / `%jsf` where `callLM` fails.  It is the run the pill's `+run` is linked to at `mono` `&`
  on nomms with hints (`Compiler/CompRunHint*.lean`).  Its cases unfold by `runLCHG`'s equations
  (`simp only [runLCHR, runLCHG]`).

On nomms without hints it is `runLCMR` (`runLCHR_noHint`), and in an environment with no ring it
is `runLCH` (`runLCHR_noRing`, both `CompRingRunHEq.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

abbrev runLCHR [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCHG env snd mono (callLMR env mono)

end Comp
end SkaModel
end Formalization
