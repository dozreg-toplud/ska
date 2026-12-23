import lemmas.Link.L2Base
import lemmas.Link.Mold.Sock
import lemmas.Ska.Types

/-!
# The mold `bell` (helper k2)

`+$  bell  [less=sock fol=^]`.  The model's type is the structure `Bell` (`lemmas/Run/Model/Ska/Types.lean`) with
the encoder `Bell.toNoun`; `fol` is a raw noun.  The encoder is not recursive: a script names the equation
`Bell.toNoun_mk`, not the definition.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- THE ENCODER BY CONSTRUCTOR. -/
theorem Bell.toNoun_mk (s : Sock) (f : Noun) : (Bell.mk s f).toNoun = C s.toNoun f := rfl

/-- Every bell is a cell. -/
theorem Bell.toNoun_wut (b : Bell) : wut b.toNoun = A 0 := rfl

theorem Bell.toNoun_ne_atom (b : Bell) (a : Nat) : b.toNoun ≠ A a := by
  cases b; simp [Bell.toNoun, A, C]

theorem Bell.atom_ne_toNoun (b : Bell) (a : Nat) : A a ≠ b.toNoun := fun h => Bell.toNoun_ne_atom b a h.symm

/-- The encoder of `bell` is injective. -/
@[simp] theorem Bell.toNoun_inj_iff {a b : Bell} : a.toNoun = b.toNoun ↔ a = b := by
  cases a; cases b
  rw [Bell.toNoun_mk, Bell.toNoun_mk]
  simp [C]

/-- A cell built from a sock's noun and a formula is the noun of a bell. -/
theorem bell_fold (s : Sock) (f : Noun) : C s.toNoun f = (Bell.mk s f).toNoun := rfl

/-- Where `+validate-bell` returns: the noun is `[[cape data] fol]` with a cell for `fol`, and `+validate-cape`
returned on the cape. -/
theorem Bell.ofNoun?_some {n : Noun} {b : Bell} (h : Bell.ofNoun? n = some b) :
    ∃ c d f g c', n = C (C c d) (C f g) ∧ Cape.ofNoun? c = some c' ∧ b = Bell.mk (Sock.mk c' d) (C f g) := by
  rcases n with a | ⟨hd | ⟨c, d⟩, tl | ⟨f, g⟩⟩ <;>
    simp only [Bell.ofNoun?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  obtain ⟨c', hc, rfl⟩ := h
  exact ⟨c, d, f, g, c', rfl, hc, rfl⟩

end Link
end Formalization

#print axioms Formalization.Link.Bell.toNoun_ne_atom
#print axioms Formalization.Link.Bell.toNoun_inj_iff
#print axioms Formalization.Link.Bell.ofNoun?_some
