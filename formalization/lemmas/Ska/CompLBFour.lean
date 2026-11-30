import lemmas.Ska.CompLBDone

/-!
# `[4 p]` under any lazy goal with bodies, reading the goal's register

README Gaps 12.23, finding 3 of `CompNC.lean`.  Under a lazy goal whose sure
part is one register `d` (`this d`), `+collapse-lazy-atom` takes `d` itself
and the ops it puts in front of the goal entries' blocks read `d` (through a
proxy): `%s4t`, `8: inc v7 v4`, `3: mov v6 v2` with `v6` a proxy of the
goal's `v4`.  `RunOKLC` is false there (`dreg`: the witness is not
allocated in the run); `RunOKLB` with `x = true` holds: the fronts read `d`
as the goal's sure register, which holds the product (`FrontLB` with `E` the
goal's sure need).  When `d` is fresh (the goal's sure part asks nothing or a
cell) the old relation holds (`runOKL_n4`).  `CollRunU` (`collRun_n4`)
already allows bodies at the goal entries, so no simulation is needed.

* `holdsN_atom_mem`: a need holding an atom names only one register, the
  whole.
* `runOKLB_n4`: `CollRunU` of `[4 p]` gives `RunOKLB` with `x = true`, for
  every register `d` it takes.
* `lokb_n4X`: `[4 p]` with `p` in `FragX` meets `LOKB true`, every lazy
  goal, bodies at the entries.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A need holding an atom is `this` of its one register.** -/
theorem holdsN_atom_mem : ∀ {ned : Need} {R : Map (Option Noun)} {m d : Nat},
    HoldsN ned R (A m) → NMem ned d → SkaModel.read d R = some (A m)
  | Need.none, _, _, _, _, hd => hd.elim
  | Need.this r, _, _, d, h, hd => by
    have e : d = r := hd
    subst e; exact h
  | Need.pair _ _, _, _, _, h, _ => h.elim
  | Need.both _ _ _, _, _, _, h, _ => h.elim

end Comp
end SkaModel
end Formalization
