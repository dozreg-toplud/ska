import lemmas.Run.Model.Ska.CompTop

/-!
# Auxiliary declarations of a model's induction, made ONCE (track PIL, run eleven)

A generated table proves an arm with a recursive model by `fun_induction MODEL ..`.  For a model whose `match`
has overlapping patterns (`movable`: `| _, NeedOrd.pair _ _ => false` after the pair case), the induction
principle with unfolding makes helper declarations under the MODEL's own name
(`Comp.movable.match_1.congr_eq_1._sparseCasesOn_5`, ..) in the module where the first `fun_induction` runs.  Two
tables that both prove the arm then cannot be imported together: "environment already contains
'..movable.match_1.congr_eq_1._sparseCasesOn_5' from lemmas.Link.Gen.Inter.L2" (the tables `Inter` and `Meet`).

The cure: run the induction once HERE, in a module both tables import (key `imports` of the arm's entry in
tools/linkgen/spec.txt).  The helpers then live in this module and a table finds them made.  One lemma per such
model; the statements say nothing (`x = x`), the proofs exist for their side effect on the environment.

Models that do not need it (their inductions are run in several tables and import together): `laxOut`,
`needToOrd`, `flattenNeed`, `uniOrd`, `patchProd`, `needOrdEdit`.
-/

namespace Formalization
namespace Link
namespace Once

open SkaModel SkaModel.Comp

/-- The induction of `movable` (tables `Inter`, `Meet`). -/
theorem movable_once (l t : NeedOrd) : movable l t = movable l t := by
  fun_induction movable l t <;> rfl

end Once
end Link
end Formalization

#print axioms Formalization.Link.Once.movable_once
