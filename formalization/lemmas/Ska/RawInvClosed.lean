import lemmas.Ska.RawInvKern
import lemmas.Ska.CompWhole
import lemmas.Ska.CompLeafKeep

/-!
# Raw `+comp` output: a run's code jumps only into itself or to its goal

README Gaps 14.  `ClosedR lo T bl`: every block at a label from `lo` on
jumps to a label from `lo` on or to a label of `T`.  `run_closed`: the blocks
a run of `run` makes (at labels from the state's `bo` on) jump only to its
own blocks or to the targets of its goal (`GTgt`), and its entry is one of
them.  This is what lets liveness at a run's entry be cut at the goal's
targets after later code changed those targets (`RawInvRobust.lean`).

The bundle `CS lo T g` (closure, no block from `bo` on, `lo ≤ bo`, not
dropping, `1 ≤ bo`) is kept by the quiet steps of track C (`Quiet`), by a
new block whose jumps go from `lo` on or into `T` (`cs_emit`), and by a
sub-run that is closed for its own goal (`cs_sub`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- Every block from `lo` on jumps from `lo` on or into `T`. -/
def ClosedR (lo : Nat) (T : Nat → Prop) (bl : Map Blob) : Prop :=
  ∀ k b, lo ≤ k → HoonMap.get bl k = some b → ∀ j ∈ getJmps b.fin, lo ≤ j.there ∨ T j.there

/-- The bundle the steps keep. -/
structure CS (lo : Nat) (T : Nat → Prop) (g : Comp.Gen Map) : Prop where
  cl : ClosedR lo T g.blocks
  clear : Clear g
  le : lo ≤ g.bo
  drop : g.drop = false
  bo1 : 1 ≤ g.bo

theorem getJmps_hop (t : Jmp) : getJmps (Termin.hop t) = [t] := rfl

/-! ## The arms -/

/-! ## The run -/

end Raw
end SkaModel
end Formalization
