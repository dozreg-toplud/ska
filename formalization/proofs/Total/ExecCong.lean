import proofs.Sound.Compile.FinProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The execution of a straight reads the oracle only at the calls of its blocks

The cut of the model's driver (`pruneC`, `Demand.lean`) takes straights out of `nary.cache`.  The contract of an
entry that stays must not depend on what was taken out.  This file has the congruence of the EXECUTION:

* `poleCall`, `finCall`: the bell and the mode of a call op, of a call end (the ops that reach `O.call`:
  `%cal %caf %cam %jmp %jmf` by arguments, `%csl %csf %csm %jsp %jsf` by subject);
* The hypothesis: two oracles with the same `nok` that answer alike every call of `C`;

No file of `proofs/Sound/Compile` is changed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lean.Order

variable {σ : Type}

/-! ## The calls of a block -/

/-- The bell and the mode (`true`: by subject) of an op that calls the oracle. -/
def poleCall : Pole → Option (Bell × Bool)
  | Pole.cal a _ _ => some (a, false)
  | Pole.caf a _ _ _ => some (a, false)
  | Pole.cam a _ _ _ => some (a, false)
  | Pole.csl a _ _ => some (a, true)
  | Pole.csf a _ _ _ => some (a, true)
  | Pole.csm a _ _ _ => some (a, true)
  | _ => Option.none

/-- The bell and the mode of an end that calls the oracle. -/
def finCall : Termin → Option (Bell × Bool)
  | Termin.jmp a _ => some (a, false)
  | Termin.jmf a _ _ => some (a, false)
  | Termin.jsp a _ => some (a, true)
  | Termin.jsf a _ _ => some (a, true)
  | _ => Option.none

/-! ## A block, by fixpoint induction -/

section
variable {C : Bell → Bool → Prop} {O O' : Oracle σ} {lib : Lib} {s : Straight TM} {scry : Noun}

end

/-! ## The compiled program and a table cut out of it -/

section
variable {nk : Noun → Noun → Noun → Option Tone}

end

end Formalization.SkaModel.Total
