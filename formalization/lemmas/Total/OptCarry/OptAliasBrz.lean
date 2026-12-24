import lemmas.Total.OptCarry.OptAliasResult

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasBrz.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# Invariants of the walk of `+alias` for the pill link

Three facts of every state of `aliasWalk`, on any input (no `TopoInvR`, no
`DInvS`: the link `AliasLink` assumes only that the blocks have no `%lti`).

* **`BrzInv`**: a `%brz` end of `new` at `p` has a test register `s` whose
  facts in `info p` exist and have no `hasImm`.  The refinement after a
  single predecessor's `%brz` (`aliasStart`, `is-loob:(~(got by info) s)` in
  the Hoon) reads `isLoob` of those facts, which the link's `InfoRel` fixes
  only up to `loobImm`; with no `hasImm` it fixes it exactly
  (`brzInv_loob`, and `InfoEq.isLoob` of `OptAliasPerm.lean`).  `aliasFin`
  keeps or makes a `%brz` only on a test register with no `hasImm`
  (`afin_brz`), and stores the facts it read as `info o` with the block
  (`brzInv_block`, `brzInv_walk`, `brzInv_empty`).
* **`RevNodup`**: the lists of `rev` have no duplicates (`dedupN`, then
  `erase`: `revNodup_init`, `revNodup_block`, `revNodup_walk`), so the
  Hoon's `pre` (a set) and the model's `g.rev o` with the same members are
  permutations (`perm_of_nodup`).
* **`aliasM_noLti`**: the result of `aliasM` has no `%lti` end when its input
  has none (`noLti_block`, `noLti_walk`), with no other hypothesis.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- What a walked block of `aliasBlock` is: the steps, each as it returned. -/
theorem aliasBlock_walked {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (hw : ¬(g.rev o = [] ∧ o ≠ 0)) :
    ∃ (b : Blob) (rb : List Pole × ABody) (rf : Termin × (Nat → List Nat) × Bool), HoonMap.get bl o = some b ∧
      aliasFin rb.2.old rb.2.loc g.rev g.folded o b.fin = some rf ∧
      g' = { new := HoonMap.put g.new o { par := b.par, body := rb.1, fin := rf.1 }
             old := rb.2.old
             info := updA g.info o (some rb.2.loc)
             imms := updA g.imms o (some rb.2.imml)
             rev := rf.2.1
             folded := rf.2.2 } := by
  unfold aliasBlock at h
  rw [if_neg hw] at h
  obtain ⟨info, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨edges, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨loc0, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rb, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rf, hrf, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨b, rb, rf, hb, hrf, rfl⟩

/-- A dropped block of `aliasBlock` changes only `folded` and `rev`. -/
theorem aliasBlock_dropped {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (hw : g.rev o = [] ∧ o ≠ 0) :
    ∃ b, HoonMap.get bl o = some b ∧
      g' = { g with folded := true, rev := (getJmps b.fin).foldl (fun acc j => delJu acc j.there o) g.rev } := by
  unfold aliasBlock at h
  rw [if_pos hw] at h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨b, hb, rfl⟩

/-! ## `rev` without duplicates -/

/-! ## No `%lti` in the result -/

end Opt
end TotOpt
end SkaModel
end Formalization
