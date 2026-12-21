import lemmas.Total.OptCarry.OptAliasAll

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasKeeps.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# Toward `KeepsB` for `+alias`: the walk at a place, the rebase, presence

Three pieces of the simulation of `+alias` (README Gaps 12.8).

* **`alias_at_of`**: at a configuration of an execution from the entry that
  passed the parameters of its block `o` and runs its body from place `k`,
  given the walk up to `o` (`pre`, the state `g1`, the start state `st0` of
  `aStart`, and the state `sta` the walk reaches after the first `k` ops),
  `AOK` and `ABInv` hold at `sta` with `Done` the `bodyDone` of the first `k`
  ops from `DoneS` (before the first dead fill), `BodyOK` holds for the ops
  from `k` up to the first dead fill, and every register read at place `k` is
  done.  With it, `akb_op` applies at each op (`ab_fresh`, `ab_src`).
* **`akept_jump`**: the agreement `AKept` at the end of the body of a jumping
  block `q`, with the walk-time state there, gives `AKept` with the `old` of
  the walk at any later point and `DoneE` there, which is what `aedge_kept`
  takes (`awa_frame_seg`, `awa_done_seg`: the frame of the walk over a part of
  `topo`).
* **`APres`**, presence: every done register present in the file before has
  its `old` present in the file after.  `+move` (`evalPass`) crashes on a
  missing register and copies a poisoned one, which `AKept` on read values
  does not see.  `apres_op` keeps it through one op (kept or dropped),
  `apass_after` gives the pass of the arguments after from presence and the
  check of the parameters, and `apres_pass` keeps it through the passes.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock

set_option linter.unusedSectionVars false

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-! ## (a) The walk at a place of a body -/

section
variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

/-- **The decomposition at the start of a body**: a block `o` reached by an
execution from the entry is in `topo`, and the walk up to it reaches a state
`g1`, walks `o` to `g2` with the start state `st0` of `aStart`, and walks the
rest to the final state. -/
theorem alias_start_parts {pick : List Nat → Nat} {nargs : Nat} {topo : List Nat} {rev : Map (List Nat)}
    {g : AGen Map} (h : aliasWalk pick nargs c.blocks topo (aliasInit rev) = some g) {o : Nat} (ho : o ∈ topo) :
    ∃ pre l g1 g2, topo = pre ++ o :: l ∧ aliasWalk pick nargs c.blocks pre (aliasInit rev) = some g1 ∧
      aliasBlock pick nargs c.blocks g1 o = some g2 ∧ aliasWalk pick nargs c.blocks l g2 = some g := by
  obtain ⟨pre, l, rfl⟩ := List.append_of_mem ho
  rw [awa_walk_append] at h
  obtain ⟨g1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [aliasWalk] at h
  obtain ⟨g2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨pre, l, g1, g2, rfl, h1, h2, h3⟩

/-- `aStart` of a block the walk does not drop. -/
theorem aStart_some {pick : List Nat → Nat} {nargs : Nat} {g g' : AGen Map} {o : Nat} {b : Blob}
    (h : aliasBlock pick nargs c.blocks g o = some g') (hne : ¬ (g.rev o = [] ∧ o ≠ 0))
    (hb : HoonMap.get c.blocks o = some b) :
    ∃ st0 rb rf, aStart nargs g o b = some st0 ∧ st0.old = g.old ∧ aliasBody pick b.body st0 = some rb ∧
      aliasFin rb.2.old rb.2.loc g.rev g.folded o b.fin = some rf ∧
      g' = AGen.mk (HoonMap.put g.new o { par := b.par, body := rb.1, fin := rf.1 }) rb.2.old
        (updA g.info o (some rb.2.loc)) (updA g.imms o (some rb.2.imml)) rf.2.1 rf.2.2 := by
  obtain ⟨info, imms, b1, edges, loc0, rb, rf, e1, e2, e3, e4, e5, e6, e7, e8⟩ := awa_block_parts h hne
  rw [hb] at e3
  cases e3
  exact ⟨_, rb, rf, aStart_of_parts e1 e2 e4 e5, rfl, e6, e7, e8⟩

end

/-! ## (b) The frame of the walk over a part of `topo`, and the rebase of `AKept` -/

/-! ## (c) Presence -/

section
variable {σ : Type}

end

/-! ### The pass -/

/-! ### Along the edge taken -/

/-! ## (d) One op of a live body, forward -/

section
variable {σ : Type}

end

/-! ## (d) The jump at the end of a block -/

/-- Two splits of a list at a member absent from both prefixes are one. -/
theorem split_unique {q : Nat} : ∀ (A A' C C' : List Nat), q ∉ A → q ∉ A' → A ++ q :: C = A' ++ q :: C' →
    A = A' ∧ C = C'
  | [], [], C, C', _, _, h => by simp only [List.nil_append, List.cons.injEq, true_and] at h; exact ⟨rfl, h⟩
  | [], a :: A', C, C', _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h2
  | a :: A, [], C, C', h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h1
  | a :: A, a' :: A', C, C', h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e1, e2⟩ := split_unique A A' C C' (fun h' => h1 (List.mem_cons_of_mem _ h'))
      (fun h' => h2 (List.mem_cons_of_mem _ h')) h.2
    exact ⟨by rw [h.1, e1], e2⟩

section
variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

end

end Opt
end TotOpt
end SkaModel
end Formalization
