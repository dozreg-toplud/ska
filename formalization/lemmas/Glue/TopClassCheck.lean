import lemmas.Glue.Answers17

/-!
# The classes of the top hypotheses: states inside a class that no poke stops at (track X5)

Track X5 (2026-12-04) read, for each hypothesis of `full17_top`, the class of states it is asked
at, and ran the pill's arms at states inside a class that no poke reaches
(`tools/hoon/topclass.hoon`, `topreg.hoon`).  This file holds the Lean half: that such a state is
inside the class.  No proof of a hypothesis is here.

* `unaryRunAt_sccOf`: the class of `hA : CalleeNeedsAlloc (UnaryRunAt ArP)` is a class of STATES,
  and it holds every reached state after `+scc-of` of ANY bell, a key of the code table or not
  (`UnaryRun` has no key premise in its first disjunct).  `hA` then asks its conclusion at every
  key of that state at which the gate record exists, not only at the bell of `+scc-of`.
  Executed there (`%nk` of the two drivers): `+scc-of` of a bell that is no key returns, and
  `+compile-unary` then returns at every key tried with the straight, n-ary map and `nary.cache`
  of the poke's own state.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan

/-- **A reached state after `+scc-of` of any bell is a state of `UnaryRunAt`**: the bell needs no
code entry. -/
theorem unaryRunAt_sccOf {Ar : ArmsP} {st1 : PSt} {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hr : PokeReach (enc flagsOf st1)) (hq : Ar.sccOf b st1.long st1.cache.sccs = some q) :
    UnaryRunAt Ar { st1 with cache := { st1.cache with sccs := q.2 } } :=
  ⟨b, st1, q, Or.inl hr, hq, rfl⟩

end Glue
end SkaModel
end Formalization
