import proofs.Link.Support.SecondFactBase
import proofs.Model.Ska.Types

/-!
# The mold `sock`

`+$  sock  [=cape data=*]` (Hoon `desk/sur/noir.hoon`), and `cape` with it.  The model's type is `Sock`
(`proofs/Model/Ska/Types.lean`: `void`, the empty set of nouns, an atom; `mk c d`, the cell `[cape data]`) with
the encoder `Sock.toNoun`; `Cape` with `Cape.toNoun`.  The entry of `proofs/generated/tools/linkgen/molds.txt` names in `simp`:
`Cape.toNoun` (recursive: its equations open at a constructor only), the two equations `Sock.toNoun_void`,
`Sock.toNoun_mk` (NOT the definition `Sock.toNoun`, see below) and `Tag.void`.

Here: the SHAPE lemmas of the two encoders, what a script needs when the Nock looks at an encoded value without
taking it apart (`?=(^ x)`, `=(x y)`, `?=(%& x)`).
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-! ## `cape`: `&`, `|` or a cell -/

/-- The noun of a cape is an atom only at `&` (0) and `|` (1). -/
theorem Cape.toNoun_eq_atom (c : Cape) (k : Nat) :
    (c.toNoun = A k) = ((c = Cape.yes ∧ k = 0) ∨ (c = Cape.no ∧ k = 1)) := by
  cases c <;> simp [Cape.toNoun, A, C, eq_comm]

theorem Cape.atom_eq_toNoun (c : Cape) (k : Nat) :
    (A k = c.toNoun) = ((c = Cape.yes ∧ k = 0) ∨ (c = Cape.no ∧ k = 1)) := by
  rw [← Cape.toNoun_eq_atom]; exact propext eq_comm

/-- The encoder of `cape` is injective: `=(a b)` on the nouns is `a = b`. -/
@[simp] theorem Cape.toNoun_inj_iff : ∀ {a b : Cape}, a.toNoun = b.toNoun ↔ a = b := by
  intro a
  induction a with
  | yes => intro b; cases b <;> simp [Cape.toNoun, A, C]
  | no => intro b; cases b <;> simp [Cape.toNoun, A, C]
  | cell h t ihh iht => intro b; cases b <;> simp [Cape.toNoun, A, C, ihh, iht]

/-! ## `sock`: `%void` or `[cape data]` -/

/-- THE ENCODER BY CONSTRUCTOR.  `Sock.toNoun` is not recursive: its definition, named in a simp set, opens at
a VARIABLE too (`match k with ..`), and `link_peek` no longer sees an encoded value to split.  A script names these
two equations instead (the `simp` of the entry), which open the encoder only at a constructor. -/
theorem Sock.toNoun_void : Sock.void.toNoun = A Tag.void := rfl
theorem Sock.toNoun_mk (c : Cape) (d : Noun) : (Sock.mk c d).toNoun = C c.toNoun d := rfl

/-- The encoder of `sock` is injective. -/
@[simp] theorem Sock.toNoun_inj_iff {a b : Sock} : a.toNoun = b.toNoun ↔ a = b := by
  cases a <;> cases b <;> simp [Sock.toNoun, A, C]

end Link
end Formalization
