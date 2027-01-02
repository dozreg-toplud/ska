import proofs.Sound.Analysis.RunStep

/-!
# The measure of the pass loop of `+analyze`

## 1. What a run of `+run` can change in an entry

* `less-code` rises.  Its cape size need not grow: a mask that `+distribute`
  builds over a cell of axes is the denormalized `[& &]`, and `+uni:ca` with a
  later `&` there turns it into `&`.  So the cape rises in the order
  `CapeLe` below, where `&` is above every cell, and `+uni:ca` only rises in
  it (`capeLe_uni_right`).
* The product only loses knowledge.
* The map can change when nothing else does.  Under a product `|+~` it goes from an axis to `~`, once.
  Under a product that knows a cell, the map either loses the provenance of a part the product
  does not know (`1` to `[2 0]`, `[2 [6 7]]` to `[2 [0 7]]`) or is spelled
  out along the cells of the product's cape (`1` to `[2 [6 7]]`, the same
  provenance).  Both are bounded by the cape of the fixed product.

## 2. The measure

Per entry, lexicographically: the cape of `less-code` in `CapeLe` (rising,
below the cape and nouns of `bus`, finitely many), the knowledge of the
product (falling), the map (for a fixed product: the number of leaves of the
product's cape whose map is not `~`, falling, then the number of cells of the
cape at which the map is an atom, falling), `indi`, then `seek` (rising under
`+msg-ca` within the cells of the first one and of `dark`).  Then the
functions found (finitely many by the argument of `AnaEnds.lean`).  Proved
here: the step of the mask (`capeLe_uni_right`).  The step of the whole entry is `run_entry_step` (`PassEntryMeasure.lean`).  That the analysis of a poke
returns is `analysisEnds` (`proofs/Top/AnalysisEnds.lean`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-- A cape that knows nothing: `|`, or a cell of such (`[| |]`, which `+con:ca`
never makes). -/
inductive CapeNo : Cape → Prop
  | no : CapeNo Cape.no
  | cell {a b : Cape} : CapeNo a → CapeNo b → CapeNo (Cape.cell a b)

/-- The order in which the mask of `less-code` rises: a cape that knows
nothing is below every cape, every cape is below `&` (so `[& &]` is below
`&`), and cells compare by parts. -/
inductive CapeLe : Cape → Cape → Prop
  | no {c : Cape} (h : CapeNo c) (d : Cape) : CapeLe c d
  | yes (c : Cape) : CapeLe c Cape.yes
  | cell {a b c d : Cape} : CapeLe a c → CapeLe b d → CapeLe (Cape.cell a b) (Cape.cell c d)

theorem capeLe_refl : ∀ c : Cape, CapeLe c c
  | Cape.yes => CapeLe.yes _
  | Cape.no => CapeLe.no CapeNo.no _
  | Cape.cell a b => CapeLe.cell (capeLe_refl a) (capeLe_refl b)

theorem capeLe_no_inv {c : Cape} (h : CapeLe c Cape.no) : CapeNo c := by
  cases h with
  | no h => exact h

/-- **`+uni:ca` only rises in `CapeLe`** over its second argument, the old
cape of `less-code` in `+run`. -/
theorem capeLe_uni_right : ∀ a b : Cape, CapeLe b (Ca.uni a b)
  | a, b => by
    unfold Ca.uni
    split
    · rename_i h; subst h; exact capeLe_refl _
    · split
      · exact CapeLe.yes _
      · exact capeLe_refl _
      · exact CapeLe.yes _
      · exact CapeLe.no CapeNo.no _
      · rename_i ah aT bh bT _
        have ih1 := capeLe_uni_right ah bh
        have ih2 := capeLe_uni_right aT bT
        unfold Ca.con
        split
        · rename_i hc
          rw [hc.1] at ih1; rw [hc.2] at ih2
          exact CapeLe.no (CapeNo.cell (capeLe_no_inv ih1) (capeLe_no_inv ih2)) _
        · exact CapeLe.cell ih1 ih2

end SkaModel
end Formalization
