import lemmas.Ska.CompLazyArms

/-!
# The one spec of `+past-fork` (track M35)

`pastFork` (`Ska/CompLazyArms.lean`) is a pure function of `+hinted`: the input where the test is
not hinted, and where it is, each fork entry's lazy bound under one bond entry at its own key
(`pastWrapL`).  `none` where `+hinted` crashes.  So the spec is one equation (`pastFork_eq`), and
the inversion every consumer reads is `pastFork_inv`: the result is the input or its wrap.  No
premise.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S]

/-- `+past-fork`'s wrap at a hinted test: each fork entry's lazy bound under one bond entry at its key. -/
def pastWrapL (laz : Lazy S) : Lazy S :=
  mk laz.sure (laz.fork.map fun e => ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)])))
    laz.bond

/-- **The spec of `+past-fork`**: the input where `nom` is not hinted, its wrap where it is. -/
theorem pastFork_eq (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) :
    pastFork cod laz nom = (hinted cod nom).map fun b => if b then pastWrapL laz else laz := by
  unfold pastFork; split <;> simp_all [pastWrapL]

theorem pastFork_inv {cod : Bell → Option Bool} {laz y : Lazy S} {nom : Nomm} (h : pastFork cod laz nom = some y) :
    y = laz ∨ y = pastWrapL laz := by
  rw [pastFork_eq] at h
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
  cases b <;> simp

end Comp
end SkaModel
end Formalization
