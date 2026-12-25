import proofs.Link.Analysis.FolLoopLink

/-!
# `+register-fast` as the pill's own run

The battery of `+register-fast` quotes the hoon core, so it is not written
out as a model.  For registrations kept as nouns (`R := Noun`), `Env.registerFast`
can be the pill's run of the gate, decoded into `[miss regs]`.  Every return of
the gate is a cell whose head is a flag (`proofs/Link/Analysis/RegisterFastShape.lean`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

/-- The gate `+register-fast` of `ana` on the products `h` and `f` of the hint
and its formula and the registrations `r`. -/
noncomputable def regFastRun (h f : Sock) (r : Noun) : Option Noun :=
  nock (C register_fast.battery (C (C h.toNoun (C f.toNoun r)) ana)) register_fast.battery

end Compiler
end Formalization
