import proofs.Sound.Compile.FinNommCap
import proofs.Sound.Run.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The oracle of the laws over answers, at the capped answers of the forward assembly

The forward induction of the assembly goes over the answers `CallAns.cap code gul c`
(`proofs/Sound/Compile/FinNommCap.lean`): a direct call answered by `nommC` of the callee (the reference with its
indirect calls capped), an indirect call by `+mink` at the fuel handed or `c`, the lesser.  The walk of (RUN) over
answers asks `OracleAtA` of the answers.  Here are two facts of the capped answers that its fields need:

* `nommC_le_nommF`: what the capped reference returns, the reference returns with the same fuel;
* `cap_ask`, `cap_ask_none`, `cap_ask_some`: what the capped answers say of a call.

`OracleAtA` itself is proved in `proofs/Sound/Compile/FwdOracle.lean` (`minkO_atA`, `srcO_atA`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

/-- What the capped reference returns, the reference returns with the same fuel. -/
theorem nommC_le_nommF (gul : Noun) (code : Bell → Option Nomm) (c : Nat) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommC libT gul code c n t s nm) (nommF libT gul code n t s nm)
  | 0, _, _, _ => fun _ h => by cases h
  | n + 1, t, s, nm => nommStep_mono libT gul code (fun t s nm => nommC_le_nommF gul code c n t s nm)
      (fun t s f r h => minkF_le libT gul (Nat.min_le_left n c) _ _ _ _ h) t s nm

/-- The capped answer at a bell that has code. -/
theorem cap_ask {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {x : Noun} {b : Bell} {nm : Nomm}
    (hb : code b = some nm) : (CallAns.cap code gul c).ask n t x b = nommC libT gul code c n t x nm := by
  show (code b).bind (fun nb => nommC libT gul code c n t x nb) = _
  rw [hb]; rfl

theorem cap_ask_none {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {x : Noun} {b : Bell}
    (hb : code b = none) : (CallAns.cap code gul c).ask n t x b = none := by
  show (code b).bind (fun nb => nommC libT gul code c n t x nb) = _
  rw [hb]; rfl

/-- A capped answer is at a bell that has code. -/
theorem cap_ask_some {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {x : Noun} {b : Bell}
    {r : Tone} (hr : (CallAns.cap code gul c).ask n t x b = some r) :
    ∃ nb, code b = some nb ∧ nommC libT gul code c n t x nb = some r := by
  cases hb : code b with
  | none => rw [cap_ask_none hb] at hr; cases hr
  | some nb => rw [cap_ask hb] at hr; exact ⟨nb, rfl, hr⟩

end Formalization.SkaModel.RunSpec
