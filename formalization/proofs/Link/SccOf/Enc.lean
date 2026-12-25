import proofs.Link.SccOf.TarjanBunt
import proofs.Link.Hoon.TreapSet
import proofs.Sound.Analysis.PokeBake

/-!
# The noun of `calls.long-ska`

On the noun `callsNoun` of the encoder, `calls`
is a map of set nouns (`callsOK_callsNoun`).
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake Tarjan Compiler

/-- The noun of `calls.long-ska`. -/
noncomputable def callsNoun (L : LongB FinMap) : Noun := L.code.toNoun fun e => FinMap.setNoun e.calls

/-- `calls.long-ska` is a map of set nouns. -/
theorem callsOK_callsNoun (L : LongB FinMap) : ScoCallsOK (callsNoun L) := by
  refine ⟨FinMap.isMap_toNoun _ _, fun k v h => ?_⟩
  obtain ⟨b, e, -, -, rfl⟩ := (FinMap.get_toNoun _ L.code k v).1 h
  exact Tree.of_isSet (FinMap.isSet_setNoun _)

end Link
end Formalization
