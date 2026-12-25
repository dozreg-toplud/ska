import proofs.Link.State.Bridge
import proofs.Sound.Analysis.PokeBake

/-!
# The baking half of `+ska-poke`: the flags and the noun of the code table

`Flags` and `codeNoun`, in the namespace `AnaR`, with the equation to the bridge's `Frame.codeNoun`.
-/

namespace Formalization
namespace Compiler
namespace AnaR

open Nock SkaModel SkaModel.Ana SkaModel.Bake

/-- The flags of a code table, as nouns `[pure total]` by bell (the old encoder's `Flags`). -/
abbrev Flags := FinMap Bell (VarEntry FinMap) → Bell → Noun

/-- The noun of `code.long-ska`: `[nomm pure total]` by bell (the old encoder's `codeNoun`). -/
noncomputable def codeNoun (fl : Flags) (code : FinMap Bell (VarEntry FinMap)) : Noun :=
  (SkaModel.Frame.mapK (fun b e => C e.nomm.toNoun (fl code b)) code).toNoun fun x => x

end AnaR
end Compiler
end Formalization
