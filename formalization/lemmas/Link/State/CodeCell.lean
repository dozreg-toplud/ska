import lemmas.Link.State.PokeArm

/-!
# `codeCell`: a bell with code has a formula that is a cell (track CC, run one, 2026-12-23)

What was the field `codeCell` of `PokeOwed` (`lemmas/Link/State/PokeCrash.lean`) until 2026-12-23 is a THEOREM here,
word for word: **`codeCell_thm`**.  The field is gone; `domP`'s `acc` reads `codeCell_ok`.

Since this run the fact is a clause of `OkX` (`lemmas/Link/State/OkX.lean`: `codeCell`, with `memoCell` beside it,
which the induction needs), so the theorem is a projection, and `InvP` is not read.  The content is

* `Frame.okX_emptyN`: the empty state (both tables empty);
* `Frame.okKeptX`: the three issued pokes keep the clause; `%full` by `Total.scanArmX_codeCell`
  (`lemmas/Total/CodeCellScan.lean`: the scan arm returns at a cell formula only, the identities of the call graph
  are the root and callees `[sock [fa fb]]`, a new bell of the table has a datum of this poke or an entry of the
  memo under its formula), `%dire` and `%fast` leave `long`.

WHY A CLAUSE AND NOT A CONSEQUENCE OF `InvP`: the scan's invariant `InvB` is kept at any root
(`Bake.skaPokeB_sound` has no hypothesis on the root's formula), an atom formula included, and a scan at an atom
root stored a bell with that formula before F1 (`Shape.other`).  So `InvP` alone does not exclude such a table.

`memoCell_ok`: the same for the memo's formulas (the other clause).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Total Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Compiler
open Formalization.SkaModel.Frame

/-- A bell with code has a formula that is a cell, at a state with `OkX`. -/
theorem codeCell_ok {st : SX} (hok : OkX st) {b : Bell} {e : VarEntry FinMap}
    (he : Treap.get st.long.code b = some e) : ∃ f g, b.fol = Noun.cell f g :=
  hok.codeCell b e he

/-- A formula with an entry in the memo is a cell, at a state with `OkX`. -/
theorem memoCell_ok {st : SX} (hok : OkX st) : MemoCells st.long.memo := hok.memoCell

/-- **THE FORMER FIELD `codeCell` OF `PokeOwed`, A THEOREM**: a bell with code has a formula that is a cell. -/
theorem codeCell_thm : ∀ (st : SX), InvP st → OkX st → ∀ (b : Bell) e, Treap.get st.long.code b = some e →
    ∃ f g, b.fol = Noun.cell f g :=
  fun st _ hok b e he => codeCell_ok hok he

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.codeCell_thm
