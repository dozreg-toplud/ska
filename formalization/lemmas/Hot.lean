import core.Statement

/-!
# `Issued`: the pokes that are issued at all, and `Hot`

The statement (`core/Statement.lean`) admits only the pokes `Outer` (`%full`, `%fast`) from
outside.  The interpreter itself issues `%full` (once per `+eval-top`) and `[%dire bell flag]`
(on the bells of the code it runs, and on the bell of a `%meaf` frame it renders).  `Issued`
is these three kinds: the reach relation of the lemma side (`PokeReach`) and the poke model
(`PokeIs`, `Assembly.PokeModel`) speak of `Issued` pokes only, so nothing is asked of a
`%jets` poke or of a noun that is no ovum.

`Hot` (a `%jets` poke that names a jet) and the tag `jets` lived in the statement until
`Reach.poke` was narrowed to `Outer`.  `Hot` is still used by track P's older keep lemmas
(`OtherKeeps*`, `pokeReachGood*` in `lemmas/Compiler/PokeLink*.lean`), which hold of every
noun that is not `Hot`; an `Issued` poke is not `Hot` (`not_hot_of_issued`).
-/

namespace Formalization
namespace Ska

open Nock

def jets : Nat := 0x7374656a        -- %jets

/-- A `%jets` poke that names at least one jet. -/
def Hot (ovo : Noun) : Prop :=
  ∃ head tail, ovo = C (A jets) (C head tail)

def dire : Nat := 0x65726964        -- %dire

/-- The pokes that are issued at all: the `Outer` ones from outside, and `[%dire bell flag]`,
which only the interpreter issues. -/
def Issued (ovo : Noun) : Prop :=
  Outer ovo ∨ ∃ b m, ovo = T3 dire b m

theorem issued_of_outer {ovo : Noun} (h : Outer ovo) : Issued ovo := Or.inl h

/-- An issued poke is not `Hot`. -/
theorem not_hot_of_issued {ovo : Noun} (h : Issued ovo) : ¬ Hot ovo := by
  rintro ⟨hd, tl, rfl⟩
  rcases h with (⟨s, f, e⟩ | ⟨r, p, e⟩) | ⟨b, m, e⟩ <;>
    simp [T3, jets, full, fast, dire] at e

/-- A poke of the statement is not `Hot`. -/
theorem not_hot_of_outer {ovo : Noun} (h : Outer ovo) : ¬ Hot ovo := by
  rintro ⟨hd, tl, rfl⟩
  rcases h with ⟨s, f, e⟩ | ⟨r, p, e⟩ <;>
    simp [T3, jets, full, fast] at e

end Ska
end Formalization
