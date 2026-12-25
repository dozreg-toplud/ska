import proofs.Model.Ska.NommA
import proofs.Model.Ska.CompDirect
import proofs.Sound.Analysis.NommAgree

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The reference over answers (`nommA`): its facts

`nommA` (`proofs/Model/Ska/NommA.lean`) is the text of `nommF` with the direct calls answered by `ask`, the indirect
ones by `askN`, both by fuel, and the frame of `%mean` given by `frm`.  Here:

1. `CallAns.ref`, `nommA_ref`: at the answers of the reference itself (`askRef`, `minkF`, the frame
   `(Tag.mean, trap)`) it IS `nommF`, at every fuel.
2. `CallAns.Mono`: the answers grow with the fuel (a definition).

No premise. -/

namespace Formalization.SkaModel

open Nock Formalization.SkaModel.Comp

/-! ## 1. The reference is the instance at its own answers -/

/-- A direct call answered by the reference of the callee with the fuel `n`. -/
def askRef (code : Bell → Option Nomm) (gul : Noun) (n : Nat) : Trace → Noun → Bell → Option Tone :=
  fun t s b => (code b).bind fun nb => nommF libT gul code n t s nb

/-- One level of the reference is one level over answers, with the calls answered by the recursion and the frame
of the reference at `%mean`. -/
theorem nommStepA_self (lib : Lib) (gul : Noun) (code : Bell → Option Nomm)
    (go : Trace → Noun → Nomm → Option Tone) (mk : Trace → Noun → Noun → Option Tone) :
    nommStepA lib gul (fun t s b => (code b).bind fun nb => go t s nb) go mk (fun _ _ trap => (Tag.mean, trap)) =
      nommStep lib gul code go mk := by
  funext t s nm
  cases nm with
  | n2 p q i =>
    cases i with
    | none => rfl
    | some bk => cases bk; rfl
  | _ => rfl

/-- The answers of the reference itself. -/
def CallAns.ref (code : Bell → Option Nomm) (gul : Noun) : CallAns where
  ask := askRef code gul
  askN := minkF libT gul

/-- **The reference is the reference over its own answers**, at every fuel. -/
theorem nommA_ref (code : Bell → Option Nomm) (gul : Noun) :
    ∀ n, nommA libT gul (CallAns.ref code gul) n = nommF libT gul code n
  | 0 => rfl
  | n + 1 => by
    show nommStepA libT gul (askRef code gul n) (nommA libT gul (CallAns.ref code gul) n)
      (minkF libT gul n) (fun _ _ trap => (Tag.mean, trap)) =
        nommStep libT gul code (nommF libT gul code n) (minkF libT gul n)
    rw [nommA_ref code gul n]
    exact nommStepA_self libT gul code _ _

/-! ## 2. The fuel -/

/-- **The answers grow with the fuel.** -/
structure CallAns.Mono (ans : CallAns) : Prop where
  ask : ∀ n t x b, OptLe (ans.ask n t x b) (ans.ask (n + 1) t x b)
  askN : ∀ n t u f, OptLe (ans.askN n t u f) (ans.askN (n + 1) t u f)

end Formalization.SkaModel
