import core.Statement

/-!
# `Hot`: a `%jets` poke that names a jet

The statement (`core/Statement.lean`) admits only the pokes `Outer` (`%full`, `%fast`).  The
poke lemmas are older and wider: they hold of every ovum that is not `Hot`.  `Hot` and the
tag `jets` lived in the statement until `Reach.poke` was narrowed to `Outer`; they live here
under the same names.
-/

namespace Formalization
namespace Ska

open Nock

def jets : Nat := 0x7374656a        -- %jets

/-- A `%jets` poke that names at least one jet. -/
def Hot (ovo : Noun) : Prop :=
  ∃ head tail, ovo = C (A jets) (C head tail)

/-- A poke of the statement is not `Hot`. -/
theorem not_hot_of_outer {ovo : Noun} (h : Outer ovo) : ¬ Hot ovo := by
  rintro ⟨hd, tl, rfl⟩
  rcases h with ⟨s, f, e⟩ | ⟨r, p, e⟩ <;>
    simp [T3, jets, full, fast] at e

end Ska
end Formalization
