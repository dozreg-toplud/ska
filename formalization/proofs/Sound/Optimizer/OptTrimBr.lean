import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptDriverTopo

/-!
# `+trim-trace-hints` and the block invariant of the driver

* `trim_shape`, `trim_fieldD`: `+trim-trace-hints` changes the bodies only and keeps `DInv`.
* `DInvT`: the block invariant `DInv` together with a clause `Br`, by default none.  (The pass that paired the
  frames by key needed a bracket of the blocks there; the pass that pairs them by stack needs nothing of its input,
  `trim_keeps`.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

section
variable [MapKeys Map]

/-- `+trim-trace-hints` keeps the parameters and the end of every block. -/
theorem trim_shape {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimTraceHints bl topo rev = some bl') :
    SameShape bl bl' ∧ ∀ k, (HoonMap.get bl' k).isSome = (HoonMap.get bl k).isSome := by
  obtain ⟨M, hM, -⟩ := trimTraceHints_mask h
  refine ⟨fun k b' hb' => ?_, fun k => ?_⟩
  · rw [hM] at hb'
    obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact ⟨b, hb0, rfl, rfl⟩
  · rw [hM]; cases HoonMap.get bl k <;> rfl

/-- The block invariant with a clause `Br`, by default none. -/
def DInvT (bl : Map Blob) (Br : Map Blob → Prop := fun _ => True) : Prop := DInv bl ∧ Br bl

/-- `+trim-trace-hints` keeps `DInv` and `TopoInv`. -/
theorem trim_fieldD {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (hd : DInv bl) (hi : TopoInv bl topo rev) (h : trimTraceHints bl topo rev = some bl') :
    DInv bl' ∧ TopoInv bl' topo rev := by
  obtain ⟨hs, hm⟩ := trim_shape h
  refine ⟨sameShape_inv hs hd, topoInv_sub hi (fun k b' hb' => ?_) fun o ho => by rw [hm]; exact hi.1.2.2.1 o ho⟩
  obtain ⟨b, hb, -, hfin⟩ := hs k b' hb'
  exact ⟨b, hb, fun j' hj' => ⟨j', by rw [← hfin]; exact hj', rfl⟩⟩

end

end Opt
end SkaModel
end Formalization
