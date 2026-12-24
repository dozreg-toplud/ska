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

/-- `bellBunt_at` with the two arms at their axes in the context itself (507 = 11 below 63, 506 = 10 below 63): the
form that `slot_of_den` gives, whatever way the store of a table cuts the context. -/
theorem bellBunt_ax (lib : Lib) {ctx y : Noun} (hy : slot? 15 ctx = some y)
    (h11 : slot? 507 ctx = some sockArm) (h10 : slot? 506 ctx = some capeArm) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ident_mold.battery (C bellBunt y)) ident_mold.battery = some (Tone.zero bellBunt) := by
  rcases ctx with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, z⟩⟩⟩⟩⟩ <;> (try (simp [nock_exec] at h11; done))
  exact bellBunt_at lib hy (z := z) (z2 := z) (by simp [nock_exec]) (by simpa [nock_exec] using h11)
    (by simp [nock_exec]) (by simpa [nock_exec] using h10) gul tr

end Link
end Formalization

#print axioms Formalization.Link.bellBunt_at
#print axioms Formalization.Link.bellBunt_ax
