import lemmas.Ska.OptTrimSim
import lemmas.Total.OptCarry.OptDriverTopo

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptTrimBr.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# `TrimBr` through the passes of `+optimize-once`

`TrimBr bl K` asks of every block reachable in `bl` that its body takes the
stack `K o` to a stack that every jump target starts with.  A pass keeps it
(`trimBr_of`) when every block after is reached only through jumps whose
targets are reachable before, and the body of every reachable block after
takes `K o` to the stack its targets start with.

* `+remove-useless-branching` (`rub_trimBr`): the new `%hop` goes to the yes
  side of the old branch, whose stack is the stack at the end, and the
  epilogue `%equ` or `%lob` has no frame (`NoFrame`).
* `+remove-hops` (`hops_trimBr`): a merged block is the chain of a block and
  its one-predecessor hop targets (`MTail`); along the chain each hop target
  starts with the stack at the end of the block before (`TrimBr` of the old
  block), and the `%mov` and `%imm` ops of `hopSeg` have no frame.
* `+remove-empty-middle` (`mid_trimBr`): a jump is redirected through empty
  blocks that end in a `%hop`; an empty reachable block starts and ends with
  the same stack, so its hop target starts with the stack of the redirected
  jump's old target (`rewriteJump_br`, `rewriteHop_br`).
* `+remove-dead-code` (`dead_trimBr`): it drops only `%imm`, `%mov`, `%con`,
  `%hed`, `%tal`, which have no frame (`deadF_br`).
* `+trim-trace-hints` (`trim_trimBr`): it drops both the pushes and the pops
  of a dropped key, so the stacks after are the stacks before with the frames
  of dropped keys filtered out (`trim_br_body`; a pop of a kept key finds its
  frame on top of the filtered stack, since it was on top before).

So every pass that `+optimize-once` runs keeps `TrimBr`, but `+alias`, which
is a parameter of the driver; that is part of its field in `DriverRestT`.
`DriverRestT` is `DriverRest` with `DInvT` (`DInv` and some `TrimBr`) as the
block invariant and the field `trim` replaced by the real pass
(`trimTraceHints`), which is discharged (`trim_fieldT`).  **`optimize_keeps_restT`**:
`optimizeF` keeps the code on blocks with `DInvT`, given the fields `alias`
(with `TrimBr` of its result) and `switch`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt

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

/-! ## `+remove-hops` -/

/-! ## `+remove-empty-middle` -/

section
variable [MapKeys Map]

end

/-! ## `+remove-dead-code` -/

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
(`trim_keeps`).  No pass needs it to RETURN, and real code breaks it (the
soft `%mean`, `checks/Ska/RawInvRegCheck.lean`): totality is stated at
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
end TotOpt
end SkaModel
end Formalization
