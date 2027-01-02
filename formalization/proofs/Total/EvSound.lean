import proofs.Sound.Analysis.EvRun
import proofs.Total.EvalM

/-!
# The abstract evaluator is right: `evalM_sound`

The analysis tries a call with `+eval:ev`, whose model is `evalM` (`EvalM.lean`).  An answer of `evalM` is right at every
place the call can stand (`EvOK`, `proofs/Sound/Analysis/FoldAns.lean`).  That the Nock of the arm computes `evalM` is the
theorem `evalM_link` (`proofs/Link/Analysis/EvEvalLink.lean`).
-/

set_option autoImplicit false

namespace Formalization.SkaModel.Total

open Formalization.SkaModel Formalization.SkaModel.Ana

/-- **An answer of `evalM` is right**, on a subject of which something can be known.  The analysis makes no call on the
sock `%void`, and there an answer in part is not right: its sock is `%void` too. -/
theorem evalM_sound (c : EvCall Regs) (e : EvEnd) (hv : c.suk ≠ Sock.void) (h : evalM c = some e) :
    EvOK ⟨c.suk, c.src⟩ c.fol e := by
  unfold evalM at h
  split at h
  · cases h
  · exact eval_ok hv h

end Formalization.SkaModel.Total
