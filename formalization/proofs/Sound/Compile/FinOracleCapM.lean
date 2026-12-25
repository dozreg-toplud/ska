import proofs.Sound.Compile.FinNommAns
import proofs.Sound.Converse.BwdCap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The guard of the capped answers does not read the trace

The forward clause of the contract is concluded with the oracle asked on the calls of ONE run: the answers are
`CallAns.capM code gul c` (`proofs/Sound/Compile/FinNommAns.lean`: the capped answers, restricted to the direct calls that
`+mink` finishes with the fuel `c`).  `capM_guard`: whether `+mink` finishes with the fuel `c` does not depend on
the trace it starts with.  `proofs/Sound/Compile/FwdOracle.lean` uses it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

/-- The guard of `capM` does not read the trace. -/
theorem capM_guard (gul : Noun) (c : Nat) (t t' : Trace) (x f : Noun) :
    (minkF libT gul c t x f).isSome = (minkF libT gul c t' x f).isSome := by
  rw [minkF_trace libT gul c t x f, minkF_trace libT gul c t' x f]
  cases minkF libT gul c [] x f <;> rfl

end Formalization.SkaModel.RunSpec
