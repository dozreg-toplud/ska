import core.Statement

/-!
# `Issued`: the pokes that are issued at all, and `Hot`

The statement (`core/Statement.lean`) admits only the pokes `Outer` (`%full`, `%fast`) from
outside.  The interpreter itself issues `%full` (once per `+eval-top`) and `[%dire bell flag]`
(on the bells of the code it runs, and on the bell of a `%meaf` frame it renders).  `Issued`
is these three kinds: the reach relation of the lemma side (`PokeReach`) and the poke model
(`PokeIs`, `Assembly.PokeModel`) speak of `Issued` pokes only, so nothing is asked of a
`%jets` poke or of a noun that is no ovum.

No `Issued` poke is a `%jets` poke.
-/

namespace Formalization
namespace Ska

open Nock

def dire : Nat := 0x65726964        -- %dire

/-- The pokes that are issued at all: the `Outer` ones from outside, and `[%dire bell flag]`,
which only the interpreter issues. -/
def Issued (ovo : Noun) : Prop :=
  Outer ovo ∨ ∃ b m, ovo = T3 dire b m

theorem issued_of_outer {ovo : Noun} (h : Outer ovo) : Issued ovo := Or.inl h

end Ska
end Formalization
