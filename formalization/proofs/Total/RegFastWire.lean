import proofs.Total.RegFastRet
import proofs.Total.OptWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The poke of the instance with the model of `+register-fast`

`fullAnswersXO` (`OptWire.lean`) takes the registrations as a parameter `R` with an invariant `RG`
and two premises about them, `FastOK env RG` and `RegsOK RG X`.  At `R = Regs` (the five nouns of `regs`),
`env.registerFast = registerFastN` (the model of the Hoon's `+register-fast`, `RegFast.lean`), the readers `XN` and
the invariant `RGN`, both are theorems (`fastOK_N`, `regsOK_N`, `RegFastRet.lean`).  So here the two leave:

* **`fullAnswersXON`**: every `%full` poke returns from every state with `InvXO lib RGN`;

What is left as hypotheses: `env.he = heSock` and `env.registerFast = registerFastN` (two fields of `Env`, equations
and not premises), `SoftRetX` (proved by `softRetX_of`, `SoftRetFold.lean`) and `OptInvX` ((OPT-INV),
`optInvX_of_walkPre`, `KerfProof.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **Every `%full` poke returns**, with the model of `+register-fast` and the Hoon's `+optimize`, from every state
with `InvXO lib RGN`. -/
theorem fullAnswersXON (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs}
    {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (ho : OptInvX M Regs lib) :
    FullAnswers (pokeSF (armsXC A0 env jet fold frozen XN) (optArm passesH)) (InvXO (M := M) (H := H) lib RGN) :=
  fullAnswersXO A0 hhe (fastOK_N hrf) regsOK_N hsoft ho

end Formalization.SkaModel.Total
