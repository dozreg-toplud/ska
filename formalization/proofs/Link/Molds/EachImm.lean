import proofs.Link.Support.SecondFactBase
import proofs.Sound.Interpreter.Types

/-!
# The mold `(each [%imm n=@] @uvre)`: the sample `atom` of `+crash-need`

`|=  [o=@uwoo atom=(each [%imm n=@] @uvre) ned=need x=@]` (`desk/lib/nock-compilation.hoon`).
The model (`crashNeed`, `crashNeedS`: `proofs/Model/Ska/CompModel.lean`, `CollapseSpecSoft.lean`) takes it as
`Sum Nat Nat`: `Sum.inl n` is `%&` with `[%imm n]` (the immediate atom), `Sum.inr p` is `%|` with the register `p`.
`each` is `$%([%.y p=a] [%.n p=b])`: `%&` is the atom 0, `%|` the atom 1.  The encoder is not recursive: the entry
of `proofs/generated/tools/linkgen/molds.txt` names the two equations by constructor, not the definition.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- `(each [%imm n=@] @uvre)`: `[%& %imm n]` or `[%| p]`. -/
def eachImmNoun : Sum Nat Nat → Noun
  | Sum.inl n => C (A 0) (C (A Tag.imm) (A n))
  | Sum.inr p => C (A 1) (A p)

theorem eachImmNoun_inl (n : Nat) : eachImmNoun (Sum.inl n) = C (A 0) (C (A Tag.imm) (A n)) := rfl
theorem eachImmNoun_inr (p : Nat) : eachImmNoun (Sum.inr p) = C (A 1) (A p) := rfl

/-- Every value is a cell. -/
theorem eachImmNoun_wut (a : Sum Nat Nat) : wut (eachImmNoun a) = A 0 := by
  cases a <;> rfl

theorem eachImmNoun_ne_atom (a : Sum Nat Nat) (k : Nat) : eachImmNoun a ≠ A k := by
  cases a <;> simp [eachImmNoun, A, C]

theorem atom_ne_eachImmNoun (a : Sum Nat Nat) (k : Nat) : A k ≠ eachImmNoun a :=
  fun h => eachImmNoun_ne_atom a k h.symm

end Link
end Formalization
