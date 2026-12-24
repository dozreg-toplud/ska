import lemmas.Total.OptCarry.OptAliasStart

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasFin.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The end of a block of `+alias` (`aliasFin`, `aliasFold`)

`aliasFin` renames the registers an end reads through `old`, and folds a
two-way end whose test the facts decide: a `%clq` on a register known to be a
cell (or an atom), an `%eqq` of two registers renamed to the same one, a
`%brn` or `%brz` on a known immediate, to a hop to the side the facts give;
a `%brn` on a register known to be a loobean becomes a `%brz`, and a `%brn` on
a known immediate that is no loobean becomes `[%bom ~]`.

On a register file `R` on which the facts at the end hold (`FactsOK`) and
every register the end reads reads through `old` what it holds, the end after
takes the jump the end before takes (`takenR`, the jump of `Path.taken` on
the values; `afn_taken`), to the same block, with the arguments renamed by
`old` (**`afn_jump`**), and the edge it takes stays listed in `rev`; the end
after then goes to that block in the sense of `GoesTo` (**`afn_goesTo`**),
which is what `ast_start` needs.  An end that leaves the function or ends it
(`endR`, the end of `Path.endOf` on the values) returns the same
(**`afn_end`**), given that the test of a `%brn` holds a value (a real read,
`ReadsOK`).

`%lti` is excluded: `aliasFin` keeps it as it is without renaming its
register, which is sound only because no `%lti` exists before
`+switch-chains`, which runs after the loop that calls `+alias`.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock
variable {Map : Type → Type} [HoonMap Map]

set_option linter.unusedSectionVars false

/-- A fold keeps the edge to the side it goes to. -/
theorem afn_fold_rev {rev : Nat → List Nat} {o go cut : Nat} (h : o ∈ rev go) :
    o ∈ (aliasFold rev o go cut).2.1 go := by
  by_cases e : go = cut
  · subst e; simpa [aliasFold] using h
  · simpa [aliasFold, delJu, updA, e] using h

/-! ## Ends that leave the function -/

section
variable {σ : Type}

end

end Opt
end TotOpt
end SkaModel
end Formalization
