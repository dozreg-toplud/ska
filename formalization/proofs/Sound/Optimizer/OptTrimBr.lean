import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptDriverTopo

/-!
# `TrimBr`, the bracket of the trace hints, through a pass

`TrimBr bl K` asks of every block reachable in `bl` that its body takes the stack `K o` to a stack that every jump
target starts with.

* `trimBr_of`, `trimBr_of'`: a pass keeps it when every block after is reached only through jumps whose targets are
  reachable before, and the body of every reachable block after takes `K o` to the stack its targets start with.
* `NoFrame`, `brBody_noFrame`: ops that push and pop no frame leave the stack as it is.
* `trim_shape`, `trim_fieldD`: `+trim-trace-hints` changes the bodies only and keeps `DInv`.
* `DInvT`: the block invariant `DInv` together with a bracket.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## The general form -/

/-- An op without a frame: `brOp` leaves every stack as it is. -/
def NoFrame (op : Pole) : Prop := ∀ g, brOp g op = some g

theorem brBody_noFrame : ∀ (l : List Pole) (g : List (Option TKey)), (∀ op ∈ l, NoFrame op) → brBody g l = some g
  | [], _, _ => rfl
  | op :: l, g, h => by
    simp only [brBody, h op List.mem_cons_self g, Option.bind_some]
    exact brBody_noFrame l g (fun o ho => h o (List.mem_cons_of_mem _ ho))

/-- **`TrimBr` carried to new blocks.** -/
theorem trimBr_of {bl bl' : Map Blob} {K' : Nat → List (Option TKey)} (hK0 : K' 0 = [])
    (hr : ∀ y b' j', Reach bl y → HoonMap.get bl' y = some b' → j' ∈ getJmps b'.fin → Reach bl j'.there)
    (hb : ∀ o b', Reach bl o → HoonMap.get bl' o = some b' →
      ∃ g, brBody (K' o) b'.body = some g ∧ ∀ j ∈ getJmps b'.fin, K' j.there = g) : TrimBr bl' K' := by
  have hsub : ∀ o, Reach bl' o → Reach bl o := by
    intro o h
    induction h with
    | zero => exact Reach.zero
    | jump _ hb' hj ih => exact hr _ _ _ ih hb' hj
  exact ⟨hK0, fun o b' ho hb' => hb o b' (hsub o ho) hb'⟩

/-- `trimBr_of` with both facts of a reachable block in one. -/
theorem trimBr_of' {bl bl' : Map Blob} {K' : Nat → List (Option TKey)} (hK0 : K' 0 = [])
    (hb : ∀ o b', Reach bl o → HoonMap.get bl' o = some b' →
      ∃ g, brBody (K' o) b'.body = some g ∧ ∀ j ∈ getJmps b'.fin, K' j.there = g ∧ Reach bl j.there) :
    TrimBr bl' K' :=
  trimBr_of hK0 (fun y b' j' hy hb' hj' => by
      obtain ⟨g, -, h⟩ := hb y b' hy hb'
      exact (h j' hj').2)
    (fun o b' ho hb' => by
      obtain ⟨g, h1, h2⟩ := hb o b' ho hb'
      exact ⟨g, h1, fun j hj => (h2 j hj).1⟩)

/-! ## `+remove-useless-branching` -/

section
variable [MapKeys Map]

end

/-! ## `+remove-empty-middle` -/

section
variable [MapKeys Map]

end

/-! ## `+trim-trace-hints` -/

section
variable [MapKeys Map]

/-- `+trim-trace-hints` keeps the parameters and the end of every block. -/
theorem trim_shape {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimTraceHints bl topo rev = some bl') :
    SameShape bl bl' ∧ ∀ k, (HoonMap.get bl' k).isSome = (HoonMap.get bl k).isSome := by
  unfold trimTraceHints at h
  obtain ⟨uns, -, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨fun k b' hb' => ?_, fun k => ?_⟩
  · rw [trimRun_get] at hb'
    obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact ⟨b, hb0, rfl, rfl⟩
  · rw [trimRun_get]; cases HoonMap.get bl k <;> rfl

/-! ## The driver with `TrimBr` -/

/-- The block invariant with a clause `Br` on the trace hints: by default the
bracket `∃ K, TrimBr bl K`, which the CONTRACT of `+trim-trace-hints` needs
(`trim_keepsE`, `OptTrimSim.lean`).  No pass needs it to RETURN, and real code breaks it (the
soft `%mean`): totality is stated at
`Br = fun _ => True` (`TotInv`, `OptAliasPlain.lean`). -/
def DInvT (bl : Map Blob) (Br : Map Blob → Prop := fun bl => ∃ K, TrimBr bl K) : Prop := DInv bl ∧ Br bl

/-- `+trim-trace-hints` keeps `DInv` and `TopoInv` (no bracket asked). -/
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
