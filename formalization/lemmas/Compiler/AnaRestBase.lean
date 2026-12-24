import lemmas.Link.State.Bridge
import lemmas.Ska.PokeBake

/-!
# The baking half of `+ska-poke`: what the ported old modules stand on (track ANA, 2026-12-24)

The old tree's proofs of the pushes of `spRest` (`lemmas/Compiler/PokeLinkRest*.lean`) import the old encoder
`lemmas/Ska/PokeEnc.lean`, which sits on the old compile side (`lemmas/Ska/CompModel.lean`, not building).  They
read only two of its definitions, `Flags` and `codeNoun`.  Both are restated here, in the namespace `AnaR` of the
ported copies (`AnaRest*.lean`: the old texts with their imports cut, nothing else changed), with the equation to
the bridge's `Frame.codeNoun`.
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

/-- The bridge's noun of the code table is the old encoder's at the flags of the state. -/
theorem frame_codeNoun (fl : FinMap Bell (Bool × Bool)) (code : FinMap Bell (VarEntry FinMap)) :
    SkaModel.Frame.codeNoun fl code = codeNoun (fun _ b => SkaModel.Frame.flagsNoun (fl.1 b)) code := rfl

end AnaR
end Compiler
end Formalization
