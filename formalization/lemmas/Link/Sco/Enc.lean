import lemmas.Link.Sco.TarjanBunt
import lemmas.Compiler.TreapSet
import lemmas.Ska.PokeBake

/-!
# The miss of `+scc-of` on the encoded state (track Q)

(Helper SCO, 2026-12-23: `lemmas/Compiler/CompSccOfMissEnc.lean` moved here word for word, in the namespace
`Formalization.Link`; see `Link/Sco/Core.lean` for why.)


On track P's nouns (`callsNoun`, `sccsNoun`, copied here from `PokeLinkScc.lean`): `calls`
is a map of set nouns (`callsOK_callsNoun`), and a bell without an entry in
`sccs` looks up to `~`, so **`sccG_miss_enc`**: on a cache miss, at every
fuel, whenever `scoMiss` returns, `sccG` returns the same noun.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake Tarjan Compiler

/-- The noun of `calls.long-ska` (`PokeLinkScc.lean` 36). -/
noncomputable def callsNoun (L : LongB FinMap) : Noun := L.code.toNoun fun e => FinMap.setNoun e.calls

/-- The noun of `sccs.cache` (`PokeLinkScc.lean` 39). -/
noncomputable def sccsNoun (sc : FinMap Bell (FinMap Bell Unit)) : Noun := sc.toNoun FinMap.setNoun

/-- `calls.long-ska` is a map of set nouns. -/
theorem callsOK_callsNoun (L : LongB FinMap) : ScoCallsOK (callsNoun L) := by
  refine ⟨FinMap.isMap_toNoun _ _, fun k v h => ?_⟩
  obtain ⟨b, e, -, -, rfl⟩ := (FinMap.get_toNoun _ L.code k v).1 h
  exact Tree.of_isSet (FinMap.isSet_setNoun _)

/-- **The miss of `+scc-of` on the encoded state is `scoMiss`.** -/
theorem sccG_miss_enc (b : Bell) (L : LongB FinMap) (sc : FinMap Bell (FinMap Bell Unit)) (hb : sc.get b = none)
    (n : Nat) :
    ∀ r, scoMiss b.toNoun (callsNoun L) (sccsNoun sc) n = some r →
      sccG b.toNoun (callsNoun L) (sccsNoun sc) = some r := by
  have hg : getF mugF b.toNoun (sccsNoun sc) = some (A 0) := by
    have h := FinMap.getF_toNoun FinMap.setNoun sc b
    rw [hb] at h
    exact h
  exact sccG_missJ _ _ _ hg (callsOK_callsNoun L) n

#print axioms sccG_miss_enc

end Link
end Formalization
