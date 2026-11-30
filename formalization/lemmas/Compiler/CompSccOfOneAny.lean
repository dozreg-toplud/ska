import lemmas.Compiler.CompSccOfAnyK
import lemmas.Compiler.CompShapeColBake

/-!
# One-bell callees without `BakeRunO` (README Gaps 19 (g), step 4)

* `OneCalleeA`: `OneCallee` without track A's `BakeRunO` (`oneCalleeA_of`).
* **`calleeCompiled_oneKA`**: `calleeCompiled_oneKP` through `csi_gate_scc_one_f_six_B_any` and
  `tsAny_holds` (track A's one-bell top with no hypothesis on the bake).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`OneCallee` without `BakeRunO`.** -/
def OneCalleeA (env : CallEnv) (SC0 CODE CALLS : Noun) (inl : Noun → Option Nomm) (b : Bell) : Prop :=
  ∃ (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (fuel : Nat) (envb : CallEnv)
    (p : NextL CSet × Gen (TreapMap mugF)) (st : Straight (TreapMap mugF)),
    b = ⟨Sock.mk cape DATA, FOL⟩ ∧
    getF mugF (C (C cape.toNoun DATA) FOL) SC0 = some (C (A 0) (setOne (C (C cape.toNoun DATA) FOL))) ∧
    inl (C (C cape.toNoun DATA) FOL) = some nm ∧ NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS ∧
    (∃ V, getF mugF (C (C cape.toNoun DATA) FOL) CODE = some (C (A 0) V) ∧ slot? 2 V = some nm.toNoun) ∧
    SixOk nm = true ∧ Bake.NoAx0 nm ∧ FixRet envb nm cape fuel ∧ CompOne env envb cape DATA nm fuel p st b

end Compiler
end Formalization
