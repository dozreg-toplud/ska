import lemmas.Total.OptCarry.OptAliasPlainDriver

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/RawInvBase.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# Raw `+comp` output and the optimizer's invariant: the tools on blocks

README Gaps 14.  The fields of `OptIn` (`OptAliasPlainDriver.lean`) that are
about registers, in forms that a run of `+comp` can be followed with:

* `Defd bl r`: `r` has a definition (a parameter or an op) somewhere in
  `bl`; `DefUniq bl`: at most one, over all blocks, which gives `DefOnceR`
  (`defOnceR_of_defUniq`) and `r ∈ allDefs bl ↔ Defd bl r` (`mem_allDefs`).
* `Live bl k r`: some path from block `k` reads `r` before any definition
  of it (a parameter, an earlier op, an earlier block of the path).
  `defFirst_of_live`: `DefFirst` holds when no register that has a
  definition is live at block `0`.  Code is built backwards, from the
  continuation, so liveness is what a run can state about the code it made.
* `NoTr bl`: no trace hint op; then `TrimBr bl (fun _ => [])`
  (`trimBr_of_noTr`).
* The algebra of liveness: `OpsRF A r` (the ops `A` read `r` before
  writing it), `opsRF_append`, the block forms, and `live_frame`: liveness at
  a label below `L` does not see the blocks at labels from `L` on when
  every block below `L` jumps down.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Raw
open Formalization.SkaModel.Opt

open Nock Opt

variable {Map : Type → Type} [HoonMap Map]

/-! ## Definitions over all blocks -/

/-- `r` has a definition in `bl`. -/
def Defd (bl : Map Blob) (r : Nat) : Prop := ∃ s, DefSite bl r s

/-- The destinations of a list of ops. -/
def defsOf (A : List Pole) : List Nat := A.filterMap aliasDst

theorem mem_defsOf {A : List Pole} {r : Nat} : r ∈ defsOf A ↔ ∃ op ∈ A, aliasDst op = some r := by
  simp [defsOf, List.mem_filterMap]

theorem mem_blockDefs {b : Blob} {r : Nat} : r ∈ blockDefs b ↔ r ∈ b.par ∨ r ∈ defsOf b.body := by
  simp [blockDefs, defsOf]

/-- A definition at a place of a block is a member of its definitions. -/
theorem defSite_mem {bl : Map Blob} {r : Nat} :
    ∀ {s : Nat × Option Nat}, DefSite bl r s → ∃ b, HoonMap.get bl s.1 = some b ∧ r ∈ blockDefs b
  | (o, none), ⟨b, hb, hm⟩ => ⟨b, hb, List.mem_append_left _ hm⟩
  | (o, some i), ⟨b, op, hb, hop, hd⟩ =>
    ⟨b, hb, List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hop, hd⟩)⟩

/-- A member of the definitions of a block is defined at a place of it. -/
theorem defSite_of_mem {bl : Map Blob} {o r : Nat} {b : Blob} (hb : HoonMap.get bl o = some b)
    (h : r ∈ blockDefs b) : ∃ s, s.1 = o ∧ DefSite bl r s := by
  rcases mem_blockDefs.mp h with h | h
  · exact ⟨(o, none), rfl, b, hb, h⟩
  · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hop
    exact ⟨(o, some i), rfl, b, op, hb, hi, hd⟩

theorem defd_iff {bl : Map Blob} {r : Nat} : Defd bl r ↔ ∃ o b, HoonMap.get bl o = some b ∧ r ∈ blockDefs b := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨b, hb, hm⟩ := defSite_mem hs
    exact ⟨s.1, b, hb, hm⟩
  · rintro ⟨o, b, hb, hm⟩
    obtain ⟨s, -, hs⟩ := defSite_of_mem hb hm
    exact ⟨s, hs⟩

theorem mem_allDefs [MapKeys Map] {bl : Map Blob} {r : Nat} : r ∈ allDefs bl ↔ Defd bl r := by
  rw [defd_iff]
  unfold allDefs
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, -, h⟩
    cases hb : HoonMap.get bl o with
    | none => rw [hb] at h; simp at h
    | some b => rw [hb] at h; exact ⟨o, b, hb, h⟩
  · rintro ⟨o, b, hb, h⟩
    exact ⟨o, (MapKeys.mem_keys bl o).mpr (by rw [hb]; rfl), by rw [hb]; exact h⟩

/-! ## Liveness -/

/-! ## `DefFirst` from liveness -/

/-! ## `TrimBr` without trace hints -/

/-! ## Liveness and blocks that do not change -/

end Raw
end TotOpt
end SkaModel
end Formalization
