import lemmas.Ska.GenUp
import lemmas.Ska.SoftBondSpec

/-!
# The order `GUp` at `+soft-bond`, from its spec (track M41)

`+soft-bond` runs on the soft state `GenSf`; the order `GUp` of `GenUp.lean` is read on its `Gen` part
(`Raw.Trip` at the projection `(·.g)`).  Its spec `softBond_eq` (track M35) has no premise, so the
order follows from it alone (`up_softBond`): `bo` goes up by `3`, and unless dropping the three hops
and the tag are puts.  The soft map is not part of the order: `+soft-bond` deletes the key of the call.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`+soft-bond` goes up the order** on its `Gen` part, from its spec. -/
theorem up_softBond (nex : NextL S) (region : List Nat) :
    Raw.Trip (fun s : GenSf Map => s.g) (fun _ => True) (fun g g' : Gen Map => GUp g g') (fun _ => True)
      (softBond nex region) (fun _ _ => True) :=
  Raw.Trip.ofRel fun s x s' e => by
    obtain ⟨c, -, -, rfl⟩ := softBond_inv e
    refine ⟨Nat.le_refl _, Nat.le_add_right _ _, Nat.le_refl _, rfl, ?_, ?_, KeysUp.refl _⟩
    · show KeysUp s.g.blocks (if s.g.drop then s.g.blocks else softBondBlocks nex.th s.g)
      split
      · exact KeysUp.refl _
      · exact ((KeysUp.put _ _ _).trans (KeysUp.put _ _ _)).trans (KeysUp.put _ _ _)
    · show KeysUp s.g.tags (if s.g.drop then s.g.tags else HoonMap.put s.g.tags (s.g.bo + 1) region)
      split
      · exact KeysUp.refl _
      · exact KeysUp.put _ _ _

end Comp
end SkaModel
end Formalization
