import lemmas.Link.L2Base

/-!
# The arguments of the hops of `+fork-need` (helper k11)

`+fork-need` (Hoon 6277) passes `(turn (flatten-need ned-0) some)` as the arguments of a `%hop`; the model writes
`(flattenNeed n0).map some` in the blob it gives `+emir`.  The run builds the list of `[~ r]` item by item, so the
noun of the argument list stands as `listNoun (fun x => C (A 0) (A x)) l`; read back as the encoder of
`l.map some` (the encoder of `(list (unit @))`), the blob of the run is the blob of the model by definition.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- The list of `[~ r]` is the encoder of `map some`. -/
theorem listNoun_some_unit (l : List Nat) :
    listNoun (fun x => C (A 0) (A x)) l = listNoun (unitNoun A) (l.map some) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listNoun, List.map_cons, unitNoun, ih]

#print axioms listNoun_some_unit

end Link
end Formalization
