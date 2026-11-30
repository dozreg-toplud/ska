import lemmas.Compiler.PokeLinkJet
import lemmas.Compiler.PokeLinkHot

/-!
# The jetted root of `%full` at `jets-hot = ~` (track A)

The `%full` branch answers with the one-block `%jsf` straight only when the root bell has a
ring in `call.cole` AND `jets-hot` drives that ring (`jetRootP`, `Compiler/PokeLinkJet.lean`).
At `jets-hot = ~` the second test is `(~(has by ~) u)`, false, so the branch is dead:

* `jetRootP_hot0`: `jetRootP j (A 0) b = none` for every jets noun and bell;
* `jetRoot_none_reach`: at every reached state (P's `PGood9`, through `reach_hotEmpty`), the
  route's jetted-root test does not answer, whatever the new jets noun of `+ska-poke`.

Checked on the real compiler (`tools/hoon/stable.hoon`): six registered roots, five with a
ring, all compiled normally at `jets-hot = ~`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM SkaModel.AnnotSF FinMap

/-- **At `jets-hot = ~` the jetted-root test never answers.** -/
theorem jetRootP_hot0 (j : Noun) (b : Bell) : jetRootP j (A 0) b = none := by
  unfold jetRootP
  split
  · simp [getF]
  · rfl

/-- **The route's jetted-root test does not answer at a reached state** (any jets noun: the
one `+ska-poke` returns is read with the OLD `jets-hot`, which is `~`). -/
theorem jetRoot_none_reach {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)}
    {Cls : Straight (TreapMap mugF) → Prop} (hJ : Ar.jetRoot = jetRootP)
    (hG : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) {st : PSt}
    (hst : PokeReach (enc flagsOf st)) (j : Noun) (b : Bell) : Ar.jetRoot j st.hot b = none := by
  rw [hJ, reach_hotEmpty Cls hG st hst]
  exact jetRootP_hot0 j b

end Compiler
end Formalization
