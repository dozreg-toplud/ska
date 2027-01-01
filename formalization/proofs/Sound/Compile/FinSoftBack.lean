import proofs.Model.Ska.CoerceSoftArm

/-! # `+soft-back` at the shape `~`

Where the function returns one noun, the block of `+soft-back` does `kon` and jumps to the subject version of
the bell: the block `fail` that `+coerce-soft` made before the products in parts.  The laws of `+coerce-soft`
at the shape `~` (`proofs/Sound/Compile/FinSoft.lean`, `proofs/Total/FinPes.lean`) read it through this
equation. -/

namespace Formalization.SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-- **`+soft-back` at the shape `~`**: one block, `kon` and the jump by subject. -/
theorem softBack_one (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) :
    (softBack Rets.one kon b rin rub : CM Map Nat) = emit ⟨[], kon, jumpOpR b rin (some rub) []⟩ := by
  cases rin <;> rfl

end Formalization.SkaModel.Comp
