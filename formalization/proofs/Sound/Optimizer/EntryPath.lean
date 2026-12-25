import proofs.Sound.Optimizer.Entry

/-!
# `EntryOK` with a PATH guard: the `%clq` yes-edge

The clause "every `%hed s` / `%tal s` of a reachable block comes after a
`%cel s` of its own body" is FALSE on the raw code of a direct call: `+mono-try-call`
emits the split block `[hed r rh, tal r rt] hop ..` and, right after it, the
block `[clq r (jmp0 split) (jmp0 fail)]`, so the split is guarded by the
TERMINATOR of the block that jumps to it (for
example block 4 `[hed 2 4, tal 2 3]`, entered from block 5 `clq 2 (jmp0 4)
(jmp0 2)`).

* `ClqYes f s o`: `f` is `%clq s z w` whose no-edge `w` does not go to `o`;
  so a run that takes an edge of `f` into `o` found a cell in `s`.
* `clq_cell`: that run reads a cell in `s`.

The annotation that covers this guard and the guard by a `%cel` is `CelAnn` (`EntryPathD.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path
open TotOpt

section
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] {σ : Type}

/-! ## The path guard -/

/-- **`f` is a `%clq s` whose no-edge does not go to `o`**: a run that takes
an edge of `f` into `o` read a cell in `s`. -/
def ClqYes (f : Termin) (s o : Nat) : Prop := ∃ z w, f = Termin.clq s z w ∧ w.there ≠ o

/-! ## The cell facts of a configuration -/

/-- A taken `%clq` edge into `o` whose no-edge goes elsewhere read a cell. -/
theorem clq_cell {regs : Map (Option Noun)} {f : Termin} {s o : Nat} {j : Jmp} (hc : ClqYes f s o)
    (ht : taken regs f = some j) (hj : j.there = o) : ∃ x z, read s regs = some (C x z) := by
  obtain ⟨z, w, rfl, hw⟩ := hc
  simp only [taken, Option.map_eq_some_iff] at ht
  obtain ⟨v, hv, hjv⟩ := ht
  cases v with
  | cell x y => exact ⟨x, y, hv⟩
  | atom => simp only at hjv; subst hjv; exact absurd hj hw

end

end Glue
end SkaModel
end Formalization
