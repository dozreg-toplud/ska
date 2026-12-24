import lemmas.Link.Mold.BellGraph

/-!
# The bunt of `+$  bell` inside the bunt of `+$  pole` (track L2M, run six)

A gate whose sample holds `op=pole` (the gate of the roll over the body in `+alias`, the inner gate of
`+remove-empty-middle`) is built with `*pole` = `[%csm *bell 0 0 0]`, which the Nock makes by the mold `pole`, and that
one by the mold `bell` on `[[1 0] 0 0]`.  The mold `bell` stands at slot 15 of the context of the mold `pole`; its own
callees (`sock`, `cape`) are two arms of the core at slot 7 of that (helper k2's `bell_bunt_nock`,
lemmas/Link/Mold/BellGraph.lean).
-/

namespace Formalization
namespace Link

open Nock Pill Hoon Compiler SkaModel

/-- **The bunt of `bell`** as the mold `pole` calls it: the mold's context `y` is slot 15 of `ctx`, the core of the
two arms is slot 63. -/
theorem bellBunt_at (lib : Lib) {ctx y z z2 : Noun} (hy : slot? 15 ctx = some y) (hc : slot? 63 ctx = some z)
    (h11 : slot? 11 z = some sockArm) (hc' : slot? 63 ctx = some z2) (h10 : slot? 10 z2 = some capeArm)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ident_mold.battery (C bellBunt y)) ident_mold.battery = some (Tone.zero bellBunt) := by
  obtain rfl : z = z2 := by rw [hc] at hc'; exact Option.some.inj hc'
  have hy7 : slot? 7 y = some z := by
    rcases ctx with _ | ⟨a, _ | ⟨b, _ | ⟨c, y'⟩⟩⟩ <;> (try (simp [nock_exec] at hy; done))
    have e : y' = y := by simpa [nock_exec] using hy
    subst e
    rcases y' with _ | ⟨b', _ | ⟨c', d'⟩⟩ <;> simp_all [nock_exec]
  rw [bellMold_eq]
  exact minkR_of_nock lib gul tr (bell_bunt_nock hy7 h10 h11)

end Link
end Formalization

#print axioms Formalization.Link.bellBunt_at
